"""Registry and loader for the 25 public benchmark datasets.

Lookup order of :func:`load`
----------------------------
1. A prepared array file found below one of the directories in ``DATA_CACHE_DIR`` (several
   directories are separated like ``PATH``).  Files are matched by name *and* SHA-256, so an
   unrelated file with the same name is ignored.  These directories are never written to.
2. A file prepared earlier in ``DATA_DIR`` (default ``./data``).
3. A raw source file found in either place, again matched by name and SHA-256, from which the
   arrays are rebuilt and stored in ``DATA_DIR``.
4. With ``download=True``, the raw source is downloaded to ``DATA_DIR/raw`` first.

OpenML recipes delegate to the client if ``DATA_DIR/openml`` exists. A partial cache
can still trigger network access for missing files even with ``download=False``.
For offline runs, prepare every requested dataset first and check its status.

Classification labels are ``-1`` / ``+1``; regression responses are centred, and scaled where the
raw units are large (see the note of each entry).

Features are centred and scaled with statistics of the *whole pool*, without using the labels.  The
benchmark scripts standardise again inside every training fold, which undoes the pool scaling; a
pool-level truncation of the features stays.  Three recipes do use labels to define the task:
``crop_mapping`` shuffles some of them, ``crop_mapping_flipped`` flips 5% and
``taiwan_credit_rare`` selects cases by class to obtain 5% positives.

Command line::

    python -m reproduce.datasets list
    python -m reproduce.datasets check            # what is available locally
    python -m reproduce.datasets fetch wine_quality har   # download and prepare
"""

from __future__ import annotations

import argparse
import csv
import hashlib
import io
import os
import re
import tarfile
import urllib.request
import zipfile
from collections.abc import Callable
from dataclasses import dataclass
from functools import lru_cache
from pathlib import Path

import numpy as np

UCI = "https://archive.ics.uci.edu/static/public/"
OPENML = "https://openml.org/data/v1/download/"
RECIPE_VERSION = 2  # increase when a builder below changes its output


# ------------------------------------------------------------------------- data structures
@dataclass
class Dataset:
    """A finite pool of cases.  ``rows(idx)`` returns dense features for selected cases."""

    name: str
    X: np.ndarray
    y: np.ndarray
    task: str
    one_hot: int = 0  # number of leading columns holding global one-hot positions
    width: int | None = None  # number of columns after one-hot expansion
    sha256: str = ""  # digest of the files the arrays were read from

    def __len__(self) -> int:
        return len(self.y)

    @property
    def n_features(self) -> int:
        return self.width or self.X.shape[1]

    def rows(self, idx) -> np.ndarray:
        block = np.asarray(self.X[idx], dtype=float)
        if not self.one_hot:
            return block
        k, rest = self.one_hot, block.shape[1] - self.one_hot
        out = np.zeros((len(block), self.width))
        np.put_along_axis(out, block[:, :k].astype(int), 1.0, axis=1)
        out[:, self.width - rest :] = block[:, k:]
        return out

    def indicator_columns(self) -> np.ndarray:
        """Columns with at most two values. Pool scaling can put these outside [0, 1]."""
        k = self.one_hot
        dense = self.X[:, k:]
        low, high = dense.min(axis=0), dense.max(axis=0)
        binary = np.ones(dense.shape[1], dtype=bool)
        for i in range(0, len(dense), 8192):
            block = dense[i : i + 8192]
            binary &= ((block == low) | (block == high)).all(axis=0)
        expanded = self.n_features - dense.shape[1]
        return np.r_[np.arange(expanded), expanded + np.flatnonzero(binary)].astype(int)


@dataclass(frozen=True)
class File:
    """A file identified by name and SHA-256."""

    name: str
    sha256: str
    url: str | None = None


@dataclass(frozen=True)
class Spec:
    """Everything needed to obtain one dataset."""

    title: str
    group: str
    task: str
    shape: tuple[int, int]
    raw: tuple[File, ...]
    build: Callable[..., tuple[np.ndarray, np.ndarray]]
    prepared: tuple[File, ...] = ()
    read: Callable[..., tuple[np.ndarray, np.ndarray]] | None = None
    note: str = ""
    one_hot: int = 0
    synthetic: bool = False  # generated in memory by ``build()``


# ------------------------------------------------------------------------- numeric helpers
def _standardize(x, floor=0.0, clip=None):
    x = np.asarray(x, dtype=float)
    sd = x.std(axis=0)
    sd = np.maximum(sd, floor) if floor else np.where(sd > 0, sd, 1.0)
    x = (x - x.mean(axis=0)) / sd
    return x if clip is None else np.clip(x, -clip, clip)


def _standardize32(x):
    x = np.asarray(x, dtype=np.float32).copy()
    x -= x.mean(axis=0, dtype=float)
    x /= np.maximum(x.std(axis=0, dtype=float), 1e-7)
    return x


def _sign(mask):
    return np.where(mask, 1.0, -1.0)


def _with_products(x, squares):
    i, j = np.triu_indices(x.shape[1], 0 if squares else 1)
    return np.concatenate([x, x[:, i] * x[:, j]], axis=1)


def _arff_rows(path):
    with open(path, encoding="utf-8", errors="replace") as handle:
        for line in handle:
            if line.strip().lower() == "@data":
                break
        yield from csv.reader(handle, skipinitialspace=True)


def _table(path, member, **kwargs):
    with zipfile.ZipFile(path) as archive, archive.open(member) as handle:
        return np.loadtxt(handle, **kwargs)


# ------------------------------------------------------------------------- builders
def _wine(path):
    parts = [
        _table(path, f"winequality-{c}.csv", skiprows=1, delimiter=";") for c in ("red", "white")
    ]
    a = np.vstack(parts)
    return _standardize(a[:, :11], clip=4), (a[:, -1] - 6)


def _power(path):
    with zipfile.ZipFile(path) as outer:
        book = zipfile.ZipFile(io.BytesIO(outer.read("CCPP/Folds5x2_pp.xlsx")))
        sheet = book.read("xl/worksheets/sheet1.xml")
    a = np.array(re.findall(rb"<v>([^<>]+)</v>", sheet), dtype=float).reshape(-1, 5)[1:]
    return _standardize(a[:, :4], clip=4), (a[:, 4] - 455) / 17


def _bike(path):
    a = _table(path, "hour.csv", delimiter=",", skiprows=1, usecols=range(2, 17))
    return _standardize(a[:, :12], clip=4), (a[:, -1] - 190) / 180


def _crime(path):
    with zipfile.ZipFile(path) as archive, archive.open("communities.data") as handle:
        a = np.genfromtxt(handle, delimiter=",", dtype=float)[:, 5:]
    a = a[:, np.isfinite(a).all(axis=0)]
    return _standardize(a[:, :-1]), _standardize(a[:, -1])


def _superconductivity(path):
    a = _table(path, "train.csv", delimiter=",", skiprows=1)
    return _standardize(a[:, :-1]), _standardize(a[:, -1])


def _blog(path):
    a = _table(path, "blogData_train.csv", delimiter=",")
    return _standardize(a[:, :-1]), _standardize(np.log1p(a[:, -1]))


def _crop_rows(path, dtype=float):
    with zipfile.ZipFile(path) as archive, archive.open("WinnipegDataset.txt") as handle:
        lines = (s for s in handle if s.startswith((b"1,", b"5,")))  # corn and oats
        return np.loadtxt(lines, delimiter=",", dtype=dtype)


def _crop(path):
    a = _crop_rows(path)
    rng = np.random.default_rng(9)
    y = _sign(a[:, 0] == 1)
    mixed = rng.normal(size=len(y)) > 1  # shuffle the labels of about 16% of the rows
    y[mixed] = rng.permutation(y[mixed])
    return _standardize(a[:, 1:]), y


def _crop_flipped(path):
    a = _crop_rows(path, np.float32)
    y = _sign(a[:, 0] == 1)
    flip = np.random.default_rng(9).choice(len(y), round(0.05 * len(y)), replace=False)
    y[flip] *= -1
    return _standardize32(a[:, 1:]), y


def _openml_frame(data_id, home):
    """One-hot encode nominal columns, impute medians, drop constants, standardise."""
    from sklearn.datasets import fetch_openml

    bunch = fetch_openml(data_id=data_id, data_home=home, as_frame=False, parser="liac-arff")
    X, labels = np.asarray(bunch.data, dtype=float), np.asarray(bunch.target).astype(str)
    columns = []
    for c, name in enumerate(bunch.feature_names):
        v = X[:, c]
        if name in (bunch.categories or {}):
            code = np.where(np.isnan(v), -1, v).astype(int)
            columns += [(code == level).astype(float) for level in np.unique(code)]
        else:
            columns.append(np.where(np.isnan(v), np.nanmedian(v), v))
    A = np.column_stack(columns)
    A = A[:, A.std(axis=0) > 1e-12]
    A = ((A - A.mean(axis=0)) / A.std(axis=0)).astype(np.float32)
    levels, counts = np.unique(labels, return_counts=True)
    return A, _sign(labels == levels[counts.argmin()])


def _openml_builder(data_id, products=None):
    def build(home):
        X, y = _openml_frame(data_id, home)
        X = X.astype(float)
        if products is not None:
            X = _with_products(X, products)
        return _standardize(X), y

    return build


def _taiwan_rare(home):
    X, y = _openml_frame(42477, home)
    rng = np.random.default_rng(20261221)
    rare = np.r_[
        rng.choice(np.flatnonzero(y == 1), 1229, replace=False),
        rng.choice(np.flatnonzero(y == -1), 19 * 1229, replace=False),
    ]
    return _standardize(_with_products(X[rare].astype(float), False)), y[rare]


def _give_me_some_credit(path):
    rows = np.array(list(_arff_rows(path)), dtype=object)
    y = rows[:, 0] == "Yes"
    a = np.where(rows[:, 1:] == "?", "nan", rows[:, 1:]).astype(float)
    missing = np.isnan(a)
    a = np.where(missing, np.nanmedian(a, axis=0), a)
    a = _standardize(np.log1p(a), 1e-8, 5)
    i, j = np.triu_indices(10)
    flags = missing[:, [4, 9]].astype(float)  # monthly income and number of dependents
    X = np.c_[a, _standardize(a[:, i] * a[:, j], 1e-8, 5), _standardize(flags, 1e-8, 5),
              np.full(len(y), 2.0)]
    return X, _sign(y)


def _golub(path):
    rows = list(_arff_rows(path))
    y = np.array([r[-1].strip() == "AML" for r in rows])
    return _standardize(np.array([r[:-1] for r in rows], dtype=float), 1e-8, 5), _sign(y)


def _diabetes(path):
    import pandas as pd

    with zipfile.ZipFile(path) as archive, archive.open("diabetic_data.csv") as handle:
        frame = pd.read_csv(handle, low_memory=False, keep_default_na=False)
    frame = frame.drop_duplicates("patient_nbr", keep="first")  # first listed stay per patient
    y = frame.readmitted.eq("<30").to_numpy()
    numeric = [
        "time_in_hospital", "num_lab_procedures", "num_procedures", "num_medications",
        "number_outpatient", "number_emergency", "number_inpatient", "number_diagnoses",
    ]
    nominal = [
        "race", "gender", "age", "admission_type_id", "discharge_disposition_id",
        "admission_source_id", "medical_specialty", "max_glu_serum", "A1Cresult", "metformin",
        "insulin", "change", "diabetesMed",
    ]
    coded = pd.get_dummies(frame[nominal].astype(str), dtype=float)
    coded = coded.drop(columns=["max_glu_serum_None", "A1Cresult_None"]).to_numpy()  # not tested
    scaled = _standardize(np.log1p(frame[numeric].to_numpy(float)), 1e-8, 5)
    return np.c_[scaled, coded * 2, np.full(len(y), 2.0)], _sign(y)


def _colon(path):
    from sklearn.datasets import load_svmlight_file

    X, y = load_svmlight_file(str(path))
    return _standardize32(X.toarray()), y


def _spambase(path):
    a = _table(path, "spambase.data", delimiter=",")
    return _standardize32(a[:, :57]), 2 * a[:, 57] - 1


def _magic(path):
    a = _table(path, "magic04.data", delimiter=",", dtype=str)
    return _standardize32(a[:, :10]), _sign(a[:, 10] == "g")


def _magic_quadratic(path):
    x, y = _magic(path)
    i, j = np.triu_indices(10)
    return np.c_[x, _standardize32(x[:, i] * x[:, j])], y


def _gisette(path):
    parts = [
        _table(path, f"GISETTE/gisette_{s}.data", dtype=np.float32) for s in ("train", "valid")
    ]
    y = np.r_[_table(path, "GISETTE/gisette_train.labels"), _table(path, "gisette_valid.labels")]
    return _standardize32(np.concatenate(parts)), y


def _flight_delays(path):
    n = 539_383
    raw, maps = np.empty((n, 8), dtype=np.float32), [{} for _ in range(4)]
    for i, row in enumerate(_arff_rows(path)):
        for j, col in enumerate((0, 2, 3, 4)):  # airline, origin, destination, weekday
            raw[i, j] = maps[j].setdefault(row[col].strip(), len(maps[j]))
        raw[i, 4:] = [row[c] for c in (1, 5, 6, 7)]  # flight number, time, length, delay
    raw[:, :4] += np.cumsum([0] + [len(m) for m in maps[:-1]])
    raw[:, 4:7] = _standardize32(raw[:, 4:7])
    return raw[:, :7].copy(), 2 * raw[:, 7].astype(float) - 1


def _har(path):
    with zipfile.ZipFile(path) as outer:
        inner = zipfile.ZipFile(io.BytesIO(outer.read("UCI HAR Dataset.zip")))

    def read(kind):
        names = [f"UCI HAR Dataset/{s}/{kind}_{s}.txt" for s in ("train", "test")]
        return np.concatenate([np.loadtxt(inner.open(name)) for name in names])

    return _standardize(read("X"), clip=4), _sign(read("y") % 2 == 0)


def _mnist(path):
    with np.load(path) as a:
        X, digit = a["x_train"][:20_000].reshape(20_000, -1), a["y_train"][:20_000]
    return _standardize(X[:, X.max(axis=0) > 0], clip=4), _sign(digit % 2 == 1)


NEWS_WORDS = {"stop_words": "english", "token_pattern": r"(?u)\b[a-zA-Z]{3,}\b"}


def _news_texts(path):
    """The posts without header, footer and quotations, and whether each is technical."""
    from sklearn.datasets._twenty_newsgroups import (
        strip_newsgroup_footer,
        strip_newsgroup_header,
        strip_newsgroup_quoting,
    )

    texts, topics = [], []
    with tarfile.open(path) as archive:
        for member in archive:
            if member.isfile() and member.name.split("/")[-1].isdigit():
                text = archive.extractfile(member).read().decode("latin1")
                text = strip_newsgroup_footer(strip_newsgroup_header(text))
                texts.append(strip_newsgroup_quoting(text))
                topics.append(member.name.split("/")[-2])
    return texts, np.array([t.startswith(("comp.", "sci.")) for t in topics])


def _newsgroups(path):
    from sklearn.feature_extraction.text import TfidfVectorizer

    texts, technical = _news_texts(path)
    vectorizer = TfidfVectorizer(max_features=800, min_df=10, **NEWS_WORDS)
    X = vectorizer.fit_transform(texts).toarray()
    return _standardize(X, clip=4), _sign(technical)


def newsgroups_counts(download: bool = False):
    """Word counts of every post (CSR, all words) and labels 0/1.

    Nothing is learned from the posts except the list of words that occur, so a vocabulary,
    weights and scales can be estimated from the training rows of every single model.
    """
    from scipy import sparse
    from sklearn.feature_extraction.text import CountVectorizer

    stored = data_dir() / "prepared" / f"v{RECIPE_VERSION}" / "newsgroups_counts.npz"
    if not stored.exists():
        (item,) = REGISTRY["newsgroups"].raw
        path = find_file(item)
        if path is None:
            if not download:
                raise FileNotFoundError(f"newsgroups: {item.name} was not found; use --download")
            path = _download(item)
        texts, technical = _news_texts(path)
        counts = CountVectorizer(dtype=np.int32, **NEWS_WORDS).fit_transform(texts).tocsr()
        counts.sort_indices()
        stored.parent.mkdir(parents=True, exist_ok=True)
        partial = stored.with_suffix(".part")
        with open(partial, "wb") as handle:
            np.savez(handle, data=counts.data, indices=counts.indices, indptr=counts.indptr,
                     shape=counts.shape, y=technical)
        partial.replace(stored)
    with np.load(stored) as a:
        counts = sparse.csr_matrix((a["data"], a["indices"], a["indptr"]), shape=tuple(a["shape"]))
        return counts, a["y"].astype(float)


def _tcga(path):
    with zipfile.ZipFile(path) as outer:
        payload = io.BytesIO(outer.read(outer.namelist()[0]))
    with tarfile.open(fileobj=payload) as archive:
        members = {m.name.split("/")[-1]: m for m in archive.getmembers()}
        labels = io.TextIOWrapper(archive.extractfile(members["labels.csv"]))
        next(labels)
        tumour = dict(line.strip().split(",") for line in labels)
        data = io.TextIOWrapper(archive.extractfile(members["data.csv"]))
        next(data)
        ids, X = [], np.empty((801, 20_531))
        for i, line in enumerate(data):
            key, values = line.split(",", 1)
            ids.append(key)
            X[i] = np.array(values.split(","), dtype=float)
    classes = np.unique([tumour[i] for i in ids], return_inverse=True)[1]
    return X, classes


def _tcga_read(path):
    with np.load(path) as a:
        return _tcga_binary(a["X"], a["Y"])


def _tcga_binary(X, classes):
    return _standardize(X, 0.01), _sign(classes == np.bincount(classes).argmax())


def _riboflavin(path):
    import rdata

    parsed = rdata.parser.parse_file(str(path))

    def keep(value, attributes):
        return value

    frame = rdata.conversion.convert(parsed, constructor_dict={"data.frame": keep, "AsIs": keep})
    X = np.asarray(frame["riboflavin"]["x"], dtype=float)
    y = np.asarray(frame["riboflavin"]["y"], dtype=float)
    return _standardize(X), _standardize(y)


ANIMATE = (0, 1, 7, 8, 11, 12, 13, 14, 15, 16)  # coarse CIFAR-100 classes: animals and people


def _isotropic_gaussian():
    """Standard normal features with labels from a logistic model on their first coordinate."""
    rng = np.random.default_rng(20270101)
    X = rng.normal(size=(40_000, 100))
    return X, _sign(rng.random(len(X)) < 1 / (1 + np.exp(-2 * X[:, 0])))


def _cifar_target(coarse):
    return _sign(np.isin(coarse, ANIMATE))


def _cifar_read(features, coarse):
    X = np.load(features, mmap_mode="r").astype(float)
    X *= np.sqrt(X.shape[1]) / np.linalg.norm(X, axis=1, keepdims=True)
    return X, _cifar_target(np.load(coarse))


def _cifar(path, batch=64):
    """Penultimate ResNet-50 features (ImageNet weights); slow without a GPU."""
    import pickle

    import torch
    from torchvision.models import ResNet50_Weights, resnet50

    images, coarse = [], []
    with tarfile.open(path) as archive:
        for part in ("train", "test"):
            # The pickle is trusted only because its archive matched the registered SHA-256.
            member = archive.extractfile(f"cifar-100-python/{part}")
            content = pickle.load(member, encoding="latin1")
            images.append(content["data"].reshape(-1, 3, 32, 32))
            coarse += content["coarse_labels"]
    images = np.concatenate(images)
    weights = ResNet50_Weights.IMAGENET1K_V2
    device = "cuda" if torch.cuda.is_available() else "cpu"
    network = resnet50(weights=weights).eval().to(device)
    network.fc = torch.nn.Identity()
    transform = weights.transforms()
    X = np.empty((len(images), 2048))
    with torch.inference_mode():
        for i in range(0, len(images), batch):
            pixels = torch.tensor(images[i : i + batch], device=device).float().div_(255)
            X[i : i + batch] = network(transform(pixels)).cpu().numpy()
    X *= np.sqrt(2048) / np.linalg.norm(X, axis=1, keepdims=True)
    return X, _cifar_target(np.array(coarse))


# ------------------------------------------------------------------------- readers
def _read_npz(path):
    with np.load(path) as a:
        return a["X"], a["y"].astype(float)


def _read_ribo(path):
    with np.load(path) as a:
        return a["x"], a["y"]


def _read_pair(x_path, y_path):
    return np.load(x_path, mmap_mode="r"), np.load(y_path).astype(float)


def _read_pair01(x_path, y_path):
    return np.load(x_path, mmap_mode="r"), 2 * np.load(y_path).astype(float) - 1


def _uci(ident, slug, name, sha256):
    return (File(name, sha256, f"{UCI}{ident}/{slug}.zip"),)


def _pair(name, sha_x, sha_y, x_suffix="X"):
    return File(f"{name}{x_suffix}.npy", sha_x), File(f"{name}Y.npy", sha_y)


_CROP_RAW = _uci(525, "crop+mapping+using+fused+optical+radar+data+set", "525.zip",
                 "6068727400df7cc12b397d572c9293220cba2515aed6d7573f40cf009a571c3a")
_MAGIC_RAW = _uci(159, "magic+gamma+telescope", "magic.zip",
                  "252e0a78333c108d0ea54537b61154aa781e95a15675e65ddf9b76993617191d")
_MAGIC_Y = "559918155498ca37fbccabf367e99ebdb4033efb8c8afc0d7b507193205b86ac"

REGISTRY: dict[str, Spec] = {
    # ---------------------------------------------------------------- main benchmark (15)
    "newsgroups": Spec(
        "20 Newsgroups", "main", "classification", (18_846, 800),
        (File("news.tar.gz", "8f1b2514ca22a5ade8fbb9cfa5727df95fa587f4c87b786e15c759fa66d95610",
              "https://ndownloader.figshare.com/files/5975967"),),
        _newsgroups,
        _pair("news", "905d7bf9b19336ff51a7ef107ecac4349d434698970f8476b6677ecf4c4e1876",
              "f41fa7b52d79b818efd7b28f0354f135c84dff1795b86d0b4a5248f11cd69789", ""),
        _read_pair, "TF-IDF of 800 terms; computing or science groups against the rest"),
    "blog_feedback": Spec(
        "BlogFeedback", "main", "regression", (52_397, 280),
        _uci(304, "blogfeedback", "304.zip",
             "1ba74e5ad920f7cd037502b2968581cc695146a226a73eff52fe8ad875ed4bcf"),
        _blog,
        (File("blog.npz", "0feed0b6d609ed738b4a70685ae4117ab30e82516b430f5eaca0f7cf3d5a245c"),),
        _read_npz, "response log(1 + comments)"),
    "cifar100": Spec(
        "CIFAR-100", "main", "classification", (60_000, 2048),
        (File("cifar.tgz", "85cd44d02ba6437773c5bbd22e183051d648de2e7d6b014e1ef29b855ba677a7",
              "https://www.cs.toronto.edu/~kriz/cifar-100-python.tar.gz"),),
        _cifar,
        (File("cifar100_resnet50.npy",
              "05acd6597034d2df82bfb77d3544895a3a87e903dac241f0a76aa7f6de2db28a"),
         File("coarse.npy", "8f82fee32ea2f5f56933c623094a40d2441bd750ae3454713534ae7270f8c3d1")),
        _cifar_read, "ResNet-50 features, rows scaled to norm sqrt(d); animals and people"
                     " against the rest"),
    "communities_crime": Spec(
        "Communities and Crime", "main", "regression", (1_994, 99),
        _uci(183, "communities+and+crime", "183.zip",
             "f0dcda420cdecc4dcf58939f6e6e637969d14ac8f95da1abde495088714c5038"),
        _crime,
        (File("crime.npz", "e60b888f5d3ee277174d0825155a5975c93690c96852169f529d99005302f663"),),
        _read_npz, "columns with missing values dropped"),
    "crop_mapping": Spec(
        "Crop Mapping (Winnipeg)", "main", "classification", (86_279, 174), _CROP_RAW, _crop,
        (File("crop.npz", "56553c36a286f19e7a428757953f5d99b1b2d0195a90c2d5a7c851729d03ee48"),),
        _read_npz, "corn against oats; labels of a random 16% of rows are shuffled (fixed seed)"),
    "diabetes130": Spec(
        "Diabetes 130-US Hospitals", "main", "classification", (71_518, 168),
        _uci(296, "diabetes+130-us+hospitals+for+years+1999-2008", "uci296.zip",
             "f82ac129da2ddd2299391ff6fbae3a6a58b3edcf59ac9d7bd480c00fe453112a"),
        _diabetes,
        _pair("hospital", "c58433a7e3eb48058c8797abb370d50535960c908de8e1bec585ff9f030ee41e",
              "04d3f8db022b3a40819c9ab7ceb148ab7e513a0b3408eda58415fad85d43d12c", ""),
        _read_pair01, "first listed stay per patient; readmission within 30 days"),
    "give_me_some_credit": Spec(
        "Give Me Some Credit", "main", "classification", (150_000, 68),
        (File("46929.arff", "92c897782a049feef5de124c1e5b82a61ed9373aa7e78565f03aea3aa3be21da",
              OPENML + "22125240/GiveMeSomeCredit.arff"),),
        _give_me_some_credit,
        _pair("credit", "ebac711a6c9120a66dc110c88159b6183c30e45ea7d37fd1128ec55c7c3a5064",
              "b7f28876cb9a0f3ae87d43bc229c766dbc9522f4018250f3f27a498acfd47ad9", ""),
        _read_pair01, "10 variables, pairwise products, missingness flags, constant"),
    "golub": Spec(
        "Golub Leukemia", "main", "classification", (72, 7_129),
        (File("1104.arff", "b10d7bfd33b8b881cbf3a1a30ea3d8ebeb0fa39d741f35b6d82d59daa5fa5ed7",
              OPENML + "53987/leukemia.arff"),),
        _golub,
        _pair("golub", "94c3e273dbd2e482f4084ef63f06a8398c9e7c005765b2bdee543ce0215b52df",
              "e1d064433a77e9fa7ad7ba9640ff2180c05f3c765632874ef15ab165def1bbaf", ""),
        _read_pair01, "AML against ALL"),
    "higgs": Spec(
        "Higgs", "main", "classification", (98_050, 28), (), _openml_builder(23512),
        (File("higgs.npz", "96def2eb46e33810ef9e821a5b537913bd9bbfb94aca79a0e853661a7cbd8669"),),
        _read_npz, "OpenML 23512"),
    "power_plant": Spec(
        "Combined Cycle Power Plant", "main", "regression", (9_568, 4),
        _uci(294, "combined+cycle+power+plant", "294.zip",
             "cc7b2a4977c0a44e8221c91d9a7e5746b3c68186cff7e5c61c70af6432b98c7a"),
        _power,
        (File("power.npz", "82e1bf8fe5fd289290c443ef5c20228efffccbebc14ef6672a14d5db2b55d5ad"),),
        _read_npz, "response shifted by 455 and divided by 17"),
    "riboflavin": Spec(
        "Riboflavin", "main", "regression", (71, 4_088),
        (File("ribo.RData", "ff5c2257a46367992cfb329041ffb5fef77663761811fef8c55043c274d8d2c5",
              "https://raw.githubusercontent.com/cran/hdi/master/data/riboflavin.RData"),),
        _riboflavin,
        (File("ribo.npz", "fc219b44e00b6ae44295c9062b8996fd8f6da575c5d6b877b288c49223c88480"),),
        _read_ribo, "building from the raw file needs the optional package rdata"),
    "superconductivity": Spec(
        "Superconductivity", "main", "regression", (21_263, 81),
        _uci(464, "superconductivty+data", "464.zip",
             "87f4490d73390ff94ee01dbf0d7d32abc80b22f2c803d471765cfc46a9f6371e"),
        _superconductivity,
        (File("super.npz", "aab25829bc70a6a82e942c6c09f6a05ed9ee1267fd6d1b1c28397426450873b2"),),
        _read_npz),
    "tcga_rnaseq": Spec(
        "TCGA Pan-Cancer RNA-Seq", "main", "classification", (801, 20_531),
        _uci(401, "gene+expression+cancer+rna+seq", "rna.zip",
             "06bbb28393ed85b4365f461f20ad75996f2579af4a047945c038ec27386e3bfb"),
        lambda path: _tcga_binary(*_tcga(path)),
        (File("rna.npz", "2f9045149f47e1ddb35fb806032c9511b875698c19ecfb34bbe9b4b99e5714a8"),),
        _tcga_read, "largest tumour type against the rest"),
    "taiwan_credit": Spec(
        "Default of Credit Card Clients (Taiwan)", "main", "classification", (30_000, 276), (),
        _openml_builder(42477, products=False),
        (File("credit.npz", "0234a13662a023202c2da66ba13df8ac08da2b573e39b6565ca8da202720800c"),),
        _read_npz, "OpenML 42477; 23 variables and their pairwise products"),
    "har": Spec(
        "UCI Human Activity Recognition", "main", "classification", (10_299, 561),
        _uci(240, "human+activity+recognition+using+smartphones", "har.zip",
             "c00b803081a5c797cd5e4b83700a9810b38d53d9d84e01917e090e1fdbc81031"),
        _har,
        _pair("har", "7acc7bc7809223435a5c7c9410578296592913367e99820760e204d23b783c11",
              "f349eb334c6a9869f7b49a0f8bacd089cd1156c6f2f54a909db741ce7016b6a6", ""),
        _read_pair, "upstairs, sitting, lying against the other three activities"),
    # ---------------------------------------------------------------- literature set (7)
    "adult": Spec(
        "Adult Census Income", "literature", "classification", (48_842, 108), (),
        _openml_builder(1590),
        (File("adult.npz", "6c32372ff958bea5ae0e620f3785ef9156dd0d337373adc757dd603e51ea6dff"),),
        _read_npz, "OpenML 1590"),
    "bank_marketing": Spec(
        "Bank Marketing", "literature", "classification", (45_211, 51), (), _openml_builder(1461),
        (File("bank.npz", "ad0d6cefc0312fddafac5fde4389d9d9f90a3b6b41573c8107c22421ef56b883"),),
        _read_npz, "OpenML 1461"),
    "colon": Spec(
        "Colon Tumor", "literature", "classification", (62, 2_000),
        (File("colon.bz2", "724d7291efb9a833b8407442a27f70f64beeb86c107d7b3ce98e8c48fe878867",
              "https://www.csie.ntu.edu.tw/~cjlin/libsvmtools/datasets/binary/colon-cancer.bz2"),),
        _colon,
        _pair("colon", "3154361efe19d47eadb84af5a9da598d6cb30edd210f1a1285d55a762e885601",
              "893f6513045f53faf293f8323784f484e09de73aebb552021bde2bcc3b00937e"), _read_pair),
    "flight_delays": Spec(
        "Airlines Flight Delays", "literature", "classification", (539_383, 614),
        (File("air.arff", "c7683a90b40c2cabb1ddc950413da8efa231c058327b8c95511c40af13516c14",
              OPENML + "66526/airlines.arff"),),
        _flight_delays,
        _pair("air", "1ff5fb8d77cb6735caf420a64b94337ff6f291606afb0557b045aa0d1873175a",
              "bc374a7eb1f210dcfa901cf42b5ca691aaf7eb4abedbc9a4e0681bc7ea364341"),
        _read_pair, "four one-hot variables stored as positions, three numeric", one_hot=4),
    "gisette": Spec(
        "Gisette", "literature", "classification", (7_000, 5_000),
        _uci(170, "gisette", "gisette.zip",
             "430bb631b3e494659f13763c117f06f5aa8a269b0d8e13ccf5b71d95303f3808"),
        _gisette,
        _pair("gisette", "2fce108095cadefa04701cf539628a5a00ac8695488f701222eb7855b2bf5641",
              "8221af687eb1e4cf4c281c51394cc1381f6192e8904b82374e2838aeba3f60d4"),
        _read_pair, "labelled training and validation parts"),
    "magic": Spec(
        "MAGIC Gamma Telescope", "literature", "classification", (19_020, 10), _MAGIC_RAW, _magic,
        _pair(
            "magic", "194e8c0d0da809b83388e8759d602abc81b048288bb15329a20d528c0cabd2cc", _MAGIC_Y
        ),
        _read_pair),
    "spambase": Spec(
        "Spambase", "literature", "classification", (4_601, 57),
        _uci(94, "spambase", "spam.zip",
             "813ac1df8effac70463c09c9c4b11e8803eefcab54771af66150852bcdcd1636"),
        _spambase,
        _pair("spam", "2581398f37c86574db35ac68a234c9079cdef3c1d4d5de1c463402745ea11727",
              "9ab85c497ec1a2bf05eaba4fe983650baacfa86e49d17feb7ee61437a2c8dc23"), _read_pair),
    # ---------------------------------------------------------------- sanity checks (3)
    "bike_sharing": Spec(
        "Bike Sharing (hourly)", "sanity", "regression", (17_379, 12),
        _uci(275, "bike+sharing+dataset", "275.zip",
             "b70182d0d0508e9abbb79306ce5c0cec34869000f8220175ac83d11dbe845401"),
        _bike,
        (File("bike.npz", "c086c1d8707f51b103a0a0255e5e8bb5ffd2ff9816aba31f2884627246780b26"),),
        _read_npz, "response shifted by 190 and divided by 180"),
    "mnist": Spec(
        "MNIST", "sanity", "classification", (20_000, 696),
        (File("mnist.npz", "731c5ac602752760c8e48fbffcf8c3b850d9dc2a2aedcf2cc48468fc17b673d1",
              "https://storage.googleapis.com/tensorflow/tf-keras-datasets/mnist.npz"),),
        _mnist,
        _pair("mnist", "196f0086b8166e645e7be174d2e2c2502eed1565ecc5cc5599dc6c0a68bdfe03",
              "69f4a12fe1c3f03535904679d269c8095750dc2a37c1213f573adf59a666b323", ""),
        _read_pair, "first 20000 training images, odd against even digits"),
    "wine_quality": Spec(
        "Wine Quality", "sanity", "regression", (6_497, 11),
        _uci(186, "wine+quality", "186.zip",
             "3ed56667f4b828242bd732d7d1dd7f2861e54432239d7fa63877014cbb0304d4"),
        _wine,
        (File("wine.npz", "fb195f1324122c26c5cb251e14ca4bb773875250111e3d77b04f27a8a062f973"),),
        _read_npz, "red and white; quality minus 6"),
}

#: alternative feature sets or label rules used by some tables; not counted as extra datasets
VARIANTS: dict[str, Spec] = {
    "isotropic_gaussian": Spec(
        "Independent standard normal features", "variant", "classification", (40_000, 100), (),
        _isotropic_gaussian, note="synthetic", synthetic=True),
    "higgs_quadratic": Spec(
        "Higgs with products and squares", "variant", "classification", (98_050, 434), (),
        _openml_builder(23512, products=True),
        (File("higgs2.npz", "83d049ab573844e97eff8d1ae0b78c2523106ceebcb0c16b01215e5abae2b091"),),
        _read_npz),
    "taiwan_credit_rare": Spec(
        "Taiwan credit, 5% positives", "variant", "classification", (24_580, 276), (),
        _taiwan_rare,
        (File("credit05.npz", "ca0e25cb2ce8a1546ffcdd79a392b7b3fc37d78293f1564d4bbe9eec6c4f9359"),),
        _read_npz),
    "magic_quadratic": Spec(
        "MAGIC with products and squares", "variant", "classification", (19_020, 65), _MAGIC_RAW,
        _magic_quadratic,
        _pair("poly", "c78a3c58f4396c49a24534f66aaf108f80c3fefd8ea5b03985e4e1f856f1037b", _MAGIC_Y),
        _read_pair),
    "crop_mapping_flipped": Spec(
        "Crop Mapping, 5% flipped labels", "variant", "classification", (86_279, 174), _CROP_RAW,
        _crop_flipped,
        _pair("crop", "4839e6cb0dd385acb8fee0f1dcea66b5c993b88884a58e8f71841c3a967ac85c",
              "d5aeb95c0c7ec52ae8773b3435a2ef48f41f70d8cc863bcc43cbc0e3f678b310"), _read_pair),
    "cifar100_vit": Spec(
        "CIFAR-100, ViT-B/16 features", "variant", "classification", (60_000, 768), (), None,
        _pair("vit", "154e831ad6edd13f3991e9830db5d6c93faf49f513e74069df1d925105fa797f",
              "41029b9f70a79ffd6356ecfb7cbc0969462e9c50386d3be8b0ad81445963b59c"),
        _read_pair, "available from prepared arrays only"),
    "newsgroups_embedding": Spec(
        "20 Newsgroups, MiniLM sentence embeddings", "variant", "classification", (18_846, 384),
        (), None,
        _pair("text", "67684e0f74ba657271612b686c007b44453c721ca9f63c66d90dc44aa7cace48",
              "f41fa7b52d79b818efd7b28f0354f135c84dff1795b86d0b4a5248f11cd69789"),
        _read_pair, "available from prepared arrays only"),
}


# ------------------------------------------------------------------------- lookup
def cache_roots() -> list[Path]:
    """Read-only search directories from ``DATA_CACHE_DIR``."""
    value = os.environ.get("DATA_CACHE_DIR", "")
    return [Path(p).expanduser() for p in value.split(os.pathsep) if p]


def data_dir() -> Path:
    """Writable directory for downloads and prepared arrays, from ``DATA_DIR``."""
    return Path(os.environ.get("DATA_DIR", "data")).expanduser()


def _spec(name: str) -> Spec:
    spec = REGISTRY.get(name) or VARIANTS.get(name)
    if spec is None:
        raise KeyError(f"unknown dataset {name!r}; known: {', '.join([*REGISTRY, *VARIANTS])}")
    return spec


@lru_cache(maxsize=8)
def _index(root: str) -> dict[str, list[str]]:
    wanted = {f.name for s in [*REGISTRY.values(), *VARIANTS.values()] for f in s.prepared + s.raw}
    found: dict[str, list[str]] = {}
    for folder, subfolders, files in os.walk(root):
        subfolders.sort()
        for name in sorted(wanted.intersection(files)):
            found.setdefault(name, []).append(os.path.join(folder, name))
    return found


def _hash_file(path: str) -> str:
    digest = hashlib.sha256()
    with open(path, "rb") as handle:
        for block in iter(lambda: handle.read(1 << 22), b""):
            digest.update(block)
    return digest.hexdigest()


@lru_cache(maxsize=256)
def _cached_digest(path: str, size: int, modified: int) -> str:
    return _hash_file(path)


def _digest(path: str, *, fresh: bool = True) -> str:
    """Read the bytes by default. Metadata reuse is opt-in and process-local."""
    if fresh:
        return _hash_file(path)
    stat = os.stat(path)
    return _cached_digest(path, stat.st_size, stat.st_mtime_ns)


def find_file(item: File, *, fresh: bool = True) -> Path | None:
    """Match a registered SHA-256, refreshing directory listings and hashes by default."""
    if fresh:
        _index.cache_clear()
    for root in [*cache_roots(), data_dir() / "raw"]:
        if root.is_dir():
            for path in _index(str(root)).get(item.name, []):
                if os.path.isfile(path) and _digest(path, fresh=fresh) == item.sha256:
                    return Path(path)
    return None


def _download(item: File) -> Path:
    target = data_dir() / "raw" / item.name
    target.parent.mkdir(parents=True, exist_ok=True)
    partial = target.with_suffix(target.suffix + ".part")
    request = urllib.request.Request(item.url, headers={"User-Agent": "cvtrace-benchmarks"})
    with urllib.request.urlopen(request, timeout=120) as response, open(partial, "wb") as out:
        while block := response.read(1 << 20):
            out.write(block)
    digest = _digest(str(partial))
    if digest != item.sha256:
        raise RuntimeError(f"{item.name}: SHA-256 {digest} differs from the registered value")
    partial.replace(target)
    _index.cache_clear()
    return target


def _finish(name: str, spec: Spec, X, y, clip, sha="") -> Dataset:
    width, k = spec.shape[1], spec.one_hot
    if len(X) != spec.shape[0] or len(y) != spec.shape[0] or (not k and X.shape[1] != width):
        raise RuntimeError(f"{name}: got shape {X.shape}, expected {spec.shape}")
    if k:
        positions, categories = X[:, :k], width - (X.shape[1] - k)
        if (positions != np.floor(positions)).any() or positions.min() < 0:
            raise RuntimeError(f"{name}: one-hot positions are not non-negative integers")
        if positions.max() + 1 != categories:
            raise RuntimeError(f"{name}: one-hot positions do not match {categories} columns")
    if not (np.isfinite(X).all() and np.isfinite(y).all()):
        raise RuntimeError(f"{name}: arrays contain missing or infinite values")
    if spec.task == "classification" and set(np.unique(y)) != {-1.0, 1.0}:
        raise RuntimeError(f"{name}: labels are not -1/+1")
    if clip is not None:
        X = X.copy()
        X[:, k:] = np.clip(X[:, k:], -clip, clip)  # never the one-hot positions
    return Dataset(name, X, np.asarray(y, dtype=float), spec.task, k, width if k else None, sha)


def build(name: str, download: bool = False, *,
          fresh: bool = True) -> tuple[np.ndarray, np.ndarray]:
    """Rebuild a dataset from its raw source, ignoring prepared arrays."""
    spec = _spec(name)
    if spec.build is None:
        raise RuntimeError(f"{name}: no public recipe; prepared arrays are required")
    if spec.synthetic:
        return spec.build()
    if not spec.raw:  # obtained through the OpenML client of scikit-learn
        home = data_dir() / "openml"
        if not download and not home.exists():
            raise FileNotFoundError(f"{name}: not available locally; use download=True")
        try:
            return spec.build(str(home))
        except OSError as exc:
            if download:
                raise
            raise FileNotFoundError(
                f"{name}: OpenML cache may be incomplete. Prepare this dataset online first."
            ) from exc
    paths = []
    for item in spec.raw:
        path = find_file(item, fresh=fresh)
        if path is None:
            if not download:
                raise FileNotFoundError(
                    f"{name}: neither prepared arrays nor {item.name} were found. Set "
                    f"DATA_CACHE_DIR, or run 'python -m reproduce.datasets fetch {name}'."
                )
            path = _download(item)
        paths.append(path)
    return spec.build(*paths)


def _stored(name: str) -> Path:
    """Prepared file of the current recipe version, so older files are rebuilt."""
    return data_dir() / "prepared" / f"v{RECIPE_VERSION}" / f"{name}.npz"


def load(name: str, download: bool = False, clip: float | None = None, *,
         fresh: bool = True) -> Dataset:
    """Load a dataset by registry key.

    By default, re-read files to verify registered hashes. With fresh=False, directory
    listings and digests keyed by path, size and mtime can be stale. Locally built arrays
    have a content fingerprint but no registered reference hash.
    ``clip`` truncates the standardised features to ``[-clip, clip]``.
    """
    spec = _spec(name)
    if spec.synthetic:
        X, y = spec.build()
        digest = hashlib.sha256(X.tobytes() + y.tobytes()).hexdigest()
        return _finish(name, spec, X, y, clip, digest)
    found = [find_file(item, fresh=fresh) for item in spec.prepared]
    if found and all(found):
        X, y = spec.read(*found)
        digest = hashlib.sha256("".join(f.sha256 for f in spec.prepared).encode()).hexdigest()
        return _finish(name, spec, X, y, clip, digest)
    stored = _stored(name)
    if not stored.exists():
        X, y = build(name, download, fresh=fresh)
        _finish(name, spec, X, y, None)
        stored.parent.mkdir(parents=True, exist_ok=True)
        partial = stored.with_suffix(".part")
        with open(partial, "wb") as handle:
            np.savez(handle, X=X, y=y)
        partial.replace(stored)
    X, y = _read_npz(stored)
    return _finish(name, spec, X, y, clip, _digest(str(stored), fresh=fresh))


def status(name: str) -> str:
    """One of ``prepared``, ``built``, ``raw`` or ``missing``."""
    spec = _spec(name)
    if spec.prepared and all(find_file(f) for f in spec.prepared):
        return "prepared"
    if spec.synthetic:
        return "built"
    if _stored(name).exists():
        return "built"
    if spec.raw and all(find_file(f) for f in spec.raw):
        return "raw"
    return "missing"


def check_run_options(parser, args, *, min_replicates=1):
    """Reject invalid run sizes before loading any benchmark data."""
    for key, minimum in (("replicates", min_replicates), ("max_pool", 2), ("jobs", 1),
                         ("max_n", 1), ("seed", 0)):
        value = getattr(args, key, None)
        if value is not None and value < minimum:
            parser.error(f"--{key.replace('_', '-')} must be at least {minimum}")


def main(argv=None) -> int:
    parser = argparse.ArgumentParser(description="Benchmark datasets")
    parser.add_argument("command", choices=["list", "check", "fetch"])
    parser.add_argument("names", nargs="*", help="registry keys; default all")
    args = parser.parse_args(argv)
    names = args.names or [*REGISTRY, *(VARIANTS if args.command == "check" else ())]
    for name in names:
        if name not in REGISTRY and name not in VARIANTS:
            parser.error(f"unknown dataset {name!r}")
    failures = 0
    for name in names:
        spec = _spec(name)
        N, d = spec.shape
        line = f"{name:22s} {spec.group:10s} {spec.task:14s} {N:>7d} x {d:<6d}"
        if args.command == "list":
            print(line, spec.title)
        elif args.command == "check":
            print(line, status(name))
        else:
            try:
                load(name, download=True)
                print(line, "ready")
            except Exception as error:  # keep going; report every failure at the end
                failures += 1
                print(line, f"FAILED: {error}")
    return int(failures > 0)


if __name__ == "__main__":
    raise SystemExit(main())
