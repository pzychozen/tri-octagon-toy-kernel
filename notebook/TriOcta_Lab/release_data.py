"""Restore the losslessly compressed SIMS reference shipped with this repository."""
import gzip
import hashlib
import os
from pathlib import Path
from tempfile import NamedTemporaryFile

REFERENCE = Path(__file__).resolve().parent / "data" / "sims" / "coherence.npy"
SIZE = 121600128
DIGEST = "3ce0418ca838c658a7d6edcd5c735c654564bd0d37b8a0dff618a47b1e4ba5b3"


def ensure_reference(target=REFERENCE):
    if target.is_file():
        with target.open("rb") as source:
            if target.stat().st_size == SIZE and hashlib.file_digest(source, "sha256").hexdigest() == DIGEST:
                return
        raise RuntimeError(f"Unexpected SIMS data at {target}. Move it aside to restore the supplied data.")
    print("Restoring SIMS reference data...", flush=True)
    digest = hashlib.sha256()
    path = None
    try:
        with gzip.open(target.with_suffix(".npy.gz"), "rb") as source, NamedTemporaryFile(
            dir=target.parent, prefix=".restore-", delete=False
        ) as out:
            path = Path(out.name)
            while chunk := source.read(1024 * 1024):
                if out.tell() + len(chunk) > SIZE:
                    raise ValueError("Unexpected SIMS reference size")
                digest.update(chunk)
                out.write(chunk)
            if out.tell() != SIZE or digest.hexdigest() != DIGEST:
                raise ValueError("SIMS archive does not match the recorded reference")
        os.replace(path, target)
    finally:
        if path is not None:
            path.unlink(missing_ok=True)


if __name__ == "__main__":
    ensure_reference()
    print("SIMS archive verified.")
