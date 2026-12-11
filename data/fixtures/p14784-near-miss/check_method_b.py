"""Apply Tim McNamara's unmodified Method B to the near miss and the full archived plan."""
import argparse
import hashlib
import importlib.util
import json
from pathlib import Path

from verify import require


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("hwy", type=Path, help="path to the exact-footprint checker's hwy.py")
    args = parser.parse_args()
    spec = importlib.util.spec_from_file_location("tim_hwy", args.hwy)
    hwy = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(hwy)
    folder = Path(__file__).parent
    fixture = json.loads((folder / "fixture.json").read_text())
    digits = "".join((folder / "period.txt").read_text("ascii").split())
    raw = bytes(int(c) for c in digits)
    require(hashlib.sha256(raw).hexdigest() == fixture["period_sha256"], "wrong reference cycle")
    require(len(raw) == fixture["reference_period"], "wrong reference period")
    phase = fixture["reference_phase"]
    reads = raw[phase:] + raw[:phase]
    rule = fixture["rule"]

    # First visits fix the board needed for one copy of the observed plan.
    # Here all coordinates follow Tim's east/south convention.
    x = y = 0
    heading = 1
    first = {}
    for colour in reads:
        first.setdefault((x, y), colour)
        heading = (heading + hwy.turn_of(rule, colour)) % 4
        dx, dy = hwy.DIRS[heading]
        x, y = x + dx, y + dy
    plan = hwy.plan_from_board(rule, first, (0, 0, 1), len(reads))
    require(bytes(plan["w"]) == reads and plan["v"] == (40, -40) and plan["closes"],
            "reference period failed to replay")
    near = {(east, -north): c for east, north, _, c in fixture["cells"] if c}
    result = hwy.method_b(rule, near, plan)
    require(not result["ok_colour"] and not result["ok_position"], "expected a negative case")
    require(result["first_colour"] == (0, 0, 0, (0, 0), 6, 8), "first colour witness differs")
    require(result["first_position"] == (12, 0, 12, (0, -4), 4, 3), "first turn witness differs")
    print("Method B first_colour:", result["first_colour"])
    print("Method B first_position:", result["first_position"])
    print("first_position is the departure with the wrong turn. The positions separate one move later.")


if __name__ == "__main__":
    main()
