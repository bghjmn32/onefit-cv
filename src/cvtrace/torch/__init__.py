"""Error bars for cross-validated networks: PyTorch, Hugging Face ``Trainer``, Lightning.

``cross_val_ci``     any training code, one or two extra fits
``trainer_fit``      wraps a script around a Hugging Face ``Trainer``
``StreamingProbe``   no extra fit: reads the covariance between folds while two models train
``DropRows``, ``masked_sampler``   leave rows out and keep every batch in place
``refit_noise``      how much two identical fits differ

``import cvtrace`` does not load this module or PyTorch.
"""

try:
    import torch as _torch  # noqa: F401
except ModuleNotFoundError as error:
    raise ModuleNotFoundError(
        "cvtrace.torch needs PyTorch: pip install torch", name="torch"
    ) from error

from .._ci import CrossValCI
from .blackbox import RefitNoise, cross_val_ci, refit_noise
from .huggingface import trainer_fit
from .rows import DropRows, masked_sampler
from .streaming import StreamingProbe

__all__ = [
    "CrossValCI", "DropRows", "RefitNoise", "StreamingProbe", "cross_val_ci", "masked_sampler",
    "refit_noise", "trainer_fit",
]
