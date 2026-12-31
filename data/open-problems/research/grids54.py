"""Compare every proposed part input with a literal replay from blank."""
import csv
import hashlib
from pathlib import Path
import subprocess
import sys

if len(sys.argv) != 4:
    raise SystemExit("Usage: grids54.py LEAN_REPO GRID_DIR COMPILED_REPLAY")
repo, folder, binary = [Path(arg).resolve() for arg in sys.argv[1:]]
with (repo / "studies/op02-campaign/grids54.csv").open() as f:
    pins = list(csv.DictReader(f))
if len(pins) != 175:
    raise ValueError("expected 175 input grids")
for i, r in enumerate(pins, 1):
    path = folder / f"{i}.txt"
    if (r["n"] != "54" or int(r["index"]) != i
            or hashlib.sha256(path.read_bytes()).hexdigest() != r["sha256"]):
        raise ValueError(path)
subprocess.run([binary, folder], check=True)
