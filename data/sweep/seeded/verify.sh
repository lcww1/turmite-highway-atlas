#!/bin/bash
set -eu
export PYTHONDONTWRITEBYTECODE=1
shasum -a 256 -c SHA256SUMS
python3 check_graph.py
python3 family.py --n 5 --index 855 --word LLRLRRLL
python3 proof/verify.py graph.json
(cd proof && python3 controls.py)
(cd pump && python3 audit_family.py)
