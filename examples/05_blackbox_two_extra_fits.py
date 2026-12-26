"""A learner used as a black box: a better error bar from two extra models.

``echo_bar`` needs one function, which trains on the rows with weight 1 and returns every loss.
It sees no gradient and no checkpoint. Everything learned from the data, here the scaling and the
penalty, is learned again in every call.
"""

import warnings

import numpy as np
from sklearn.datasets import load_breast_cancer
from sklearn.ensemble import RandomForestClassifier
from sklearn.linear_model import LogisticRegressionCV
from sklearn.pipeline import make_pipeline
from sklearn.preprocessing import StandardScaler

from cvtrace import echo_bar

warnings.filterwarnings("ignore", category=FutureWarning)
n, K = 300, 5
X, y = load_breast_cancer(return_X_y=True)
rows = np.random.default_rng(0).permutation(len(y))[:n]
X, y = X[rows], y[rows]
fold = np.arange(n) % K

learners = {
    "logistic, tuned penalty": lambda: make_pipeline(
        StandardScaler(), LogisticRegressionCV(Cs=4, cv=3, max_iter=500)
    ),
    "random forest": lambda: RandomForestClassifier(60, random_state=0),
}

print(f"{'learner':24s} {'Brier':>7s} {'models':>7s} {'usual':>8s} {'echo_bar':>9s}"
      f" {'C / D':>6s} {'noise':>6s}")
for name, make in learners.items():

    def fit(w, make=make):
        model = make().fit(X[w == 1], y[w == 1])
        return (model.predict_proba(X)[:, 1] - y) ** 2

    for rounds in (1, 2):
        bar = echo_bar(fit, fold, rounds=rounds)
        print(f"{name:24s} {bar['estimate']:7.4f} {bar['models']:7d}"
              f" {bar['conventional_half']:8.4f} {bar['half']:9.4f}"
              f" {bar['ratio']:6.2f} {bar['noise_sd']:6.2f}")
