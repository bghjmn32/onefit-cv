"""The reading of ``examples/06``: the number of the two-pass probe, with nothing stored."""

import gc
import importlib.util
from pathlib import Path

import numpy as np
import pytest

torch = pytest.importorskip("torch")

from cvtrace.cvprobe import CVProbe, sgd  # noqa: E402

STATISTICS = Path("/proc/self/io")


@pytest.fixture(scope="module")
def example():
    path = Path(__file__).resolve().parents[1] / "examples" / "06_streaming_two_fold_probe.py"
    spec = importlib.util.spec_from_file_location("streaming_example", path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def draws(example, data_sets, k=0, l=1):  # noqa: E741
    torch.manual_seed(3)
    X, y = example.sample(data_sets, example.n)
    signs = torch.randint(0, 2, (example.rounds, data_sets, example.n)) * 2 - 1
    parts = (X, y, example.draw(l, data_sets) * signs, example.draw(k, data_sets))
    return tuple(x.double() for x in parts)


def two_passes(example, X, y, signs, chosen, k, l):  # noqa: E741
    """One fold model forward and the other backward, with the probe of the library."""
    K, b, h, n = example.K, example.b, example.h, example.n
    bce = torch.nn.functional.binary_cross_entropy_with_logits
    probe = CVProbe({"theta": example.start.double()},
                    lambda p, x, t: bce(example.net(p["theta"], x), t, reduction="none"),
                    lambda p, x, t: example.brier(p["theta"], x, t),
                    sgd(example.lr), X, y, steps=example.steps, K=K, seed=0)

    def centre(x):
        return (x - x.mean()) * b / (b - 1)

    products = []
    for s, a in zip(signs, chosen, strict=True):
        rows = a.nonzero()[:, 0]
        change = centre(probe.forward(k, s, s != 0)[0])
        effect = probe.reverse(l, centre(s[example.fold == l]), a != 0)
        products.append(float(effect[rows] @ change[rows - k * b]))
    models = [probe.refit(f)["theta"] for f in (k, l)]
    return models, K * (K - 1) * (b / h) ** 2 / n * np.mean(products)


@pytest.mark.parametrize("k, l", [(0, 1), (3, 2)])
def test_the_streamed_number_is_the_number_of_the_two_passes(example, k, l):  # noqa: E741
    X, y, signs, chosen = draws(example, 3, k, l)
    assert torch.all((signs != 0).sum(-1) == example.h) and torch.all(chosen.sum(-1) == example.h)
    model_k, model_l, C = example.stream(X, y, signs, chosen, k, l)
    for i in range(3):
        models, expected = two_passes(example, X[i], y[i], signs[:, i], chosen[:, i], k, l)
        assert float(C[i]) == pytest.approx(expected, rel=1e-9)
        for ours, theirs in zip((model_k[i], model_l[i]), models, strict=True):
            assert torch.allclose(ours, theirs, rtol=1e-12, atol=1e-14)  # training is not altered


@pytest.mark.skipif(not STATISTICS.exists(), reason="needs the counters of /proc")
def test_no_byte_is_written(example):
    def written():
        return int(dict(x.split(": ") for x in STATISTICS.read_text().splitlines())["wchar"])

    data = draws(example, 2)
    before = written()
    example.stream(*data)
    assert written() == before


def test_the_memory_does_not_depend_on_the_number_of_steps(example, monkeypatch):
    """Numbers in all new vectors as long as the parameters, counted before every gradient."""
    plain, held = example.slope, []

    def counted(theta, *rest):
        held.append(sum(x.numel() for x in gc.get_objects()
                        if type(x) is torch.Tensor and x.shape[-1:] == example.start.shape))
        return plain(theta, *rest)

    monkeypatch.setattr(example, "slope", counted)
    data = draws(example, 2)
    peaks = []
    gc.collect()
    gc.freeze()  # hides everything that exists already
    try:
        for steps in (5, 40):
            monkeypatch.setattr(example, "steps", steps)
            held.clear()
            example.train(0, *data[:2], data[2])
            assert len(held) == steps * (example.rounds + 1)
            peaks.append(max(held))
    finally:
        gc.unfreeze()
    assert peaks[0] == peaks[1]
    assert peaks[0] <= 6 * (example.rounds + 1) * 2 * len(example.start)


def test_the_table(example, capsys):
    torch.manual_seed(5)
    example.main(batches=1)
    lines = capsys.readouterr().out.splitlines()
    table = {line[:29].strip(): [float(x.rstrip("%")) for x in line[29:].split()]
             for line in lines[2:5]}
    naive, streamed, truth = (table[r] for r in (
        "naive, within folds", "streaming, one pair of folds", "Monte Carlo truth"))
    assert naive[1] < 0.9 < streamed[1] < 1.2 and truth[1] == 1  # width relative to the truth
    assert naive[2] < streamed[2]
    assert "on disk: 0 bytes" in lines[5]
