"""Kept for existing imports. The implementation is :mod:`reproduce.simulation`."""

import sys

from reproduce import simulation as implementation

sys.modules[__name__] = implementation  # the same module object under both names
