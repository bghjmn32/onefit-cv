"""Kept for existing imports and commands. The implementation is :mod:`reproduce.paired_power`."""

import sys
from pathlib import Path

if __package__ in (None, ""):  # executed as a file
    sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from reproduce import paired_power as implementation

if __name__ == "__main__":
    raise SystemExit(implementation.main())
sys.modules[__name__] = implementation  # the same module object under both names
