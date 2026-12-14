"""Verify all 154 additions from the fifteen-letter report sheet."""
import argparse
from pathlib import Path

from verify_expansion13 import check


if __name__=="__main__":
    if not __debug__:
        raise SystemExit("Use Python with assertions enabled")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--seeds",type=Path,help="Compare saved cycles with McNamara's pinned seeds.tsv")
    check(parser.parse_args().seeds,15)
    print("154 drawings, 174 rules, 455 comparison records, 125 length-16 matches and one companion checked.")
