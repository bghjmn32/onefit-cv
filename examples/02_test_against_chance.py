"""Is the accuracy better than chance?  Labels that are pure noise, tested at the 5% level.

The folds share training data, so cross-validated accuracy varies more than independent coin
flips.  Without signal the missing factor is a constant, sqrt(1 + 2/pi) = 1.279.
"""

import warnings

import numpy as np
from sklearn.linear_model import RidgeClassifier
from sklearn.metrics import roc_auc_score
from sklearn.model_selection import StratifiedKFold

n, d, K, repeats = 100, 200, 5, 300
b, z = n // K, 1.645
ACCURACY, AUC = np.sqrt(1 + 2 / np.pi), np.sqrt(1 + 3 / np.pi)

rng = np.random.default_rng(0)
labels = np.repeat([0, 1], n // 2)
model = RidgeClassifier(alpha=1.0)
statistic = {"accuracy": [], "AUC": []}
with warnings.catch_warnings():
    warnings.simplefilter("ignore")
    for r in range(repeats):
        X, y = rng.normal(size=(n, d)), rng.permutation(labels)
        accuracy, auc = [], []
        for train, test in StratifiedKFold(K, shuffle=True, random_state=r).split(X, y):
            score = model.fit(X[train], y[train]).decision_function(X[test])
            accuracy.append(np.mean((score > 0) == y[test]))
            auc.append(roc_auc_score(y[test], score))
        p = np.mean(accuracy)
        statistic["accuracy"].append((p - 0.5) / np.sqrt(p * (1 - p) / n))
        # Null variance of the area under the curve with b/2 cases per class, averaged over K folds
        statistic["AUC"].append((np.mean(auc) - 0.5) / np.sqrt((b + 1) / (3 * b**2) / K))

print(f"{repeats} data sets without any signal, n={n}, d={d}, K={K}, one-sided 5% test")
print(f"{'score':10s} {'usual test':>11s} {'corrected':>11s} {'factor':>8s}")
for name, factor in (("accuracy", ACCURACY), ("AUC", AUC)):
    t = np.array(statistic[name])
    print(f"{name:10s} {np.mean(t > z):11.1%} {np.mean(t / factor > z):11.1%} {factor:8.3f}")
print("The corrected test divides the usual statistic by the factor.  It trains no extra model.")
