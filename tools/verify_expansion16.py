"""Verify all 224 additions from the sixteen-letter report sheet."""
import argparse
from pathlib import Path

from verify_expansion13 import check


if __name__=="__main__":
    if not __debug__:
        raise SystemExit("Use Python with assertions enabled")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--seeds",type=Path,help="Compare saved cycles with McNamara's pinned seeds.tsv")
    check(parser.parse_args().seeds,16)
    print("224 drawings, 249 rules, 247 orders and 50 earlier records checked.")
