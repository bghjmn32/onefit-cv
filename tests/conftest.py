"""Say which floating-point host the suite runs on, and optionally narrow it.

``CVTRACE_SIMULATE_BINARY64=1`` replaces ``numpy.longdouble`` by binary64 for the whole run. This
finds range errors on a host with a wider type. It is no substitute for a run on a platform
whose ``longdouble`` is binary64, where scalar promotion, the ABI and the BLAS differ as well.
"""

import importlib
import os

import numpy as np

EXTENDED = np.finfo(np.longdouble).nmant > np.finfo(float).nmant
SIMULATED = EXTENDED and os.environ.get("CVTRACE_SIMULATE_BINARY64") == "1"

if SIMULATED:
    # These libraries read the type while they are imported.
    for name in ("scipy.stats", "sklearn", "pandas", "torch"):
        try:
            importlib.import_module(name)
        except ModuleNotFoundError:
            pass
    np.longdouble = np.float64


def pytest_report_header(config):
    kind = "binary64 (simulated)" if SIMULATED else "extended" if EXTENDED else "binary64 (native)"
    return f"longdouble: {kind}"
