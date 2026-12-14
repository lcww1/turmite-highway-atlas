"""Verify all 111 additions from the fourteen-letter report sheet."""
import argparse
from pathlib import Path

from verify_expansion13 import check


if __name__=="__main__":
    if not __debug__:
        raise SystemExit("Use Python with assertions enabled")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--seeds",type=Path,help="Compare saved cycles with McNamara's pinned seeds.tsv")
    check(parser.parse_args().seeds,14)
    print("111 drawings, 132 rules, 34 comparison records and 81 fifteen-letter matches checked.")
