"""Verify the 18 December sweep exhibits, optionally against a Field Atlas checkout."""
from pathlib import Path
import argparse
import csv
import hashlib
import json

ROOT = Path(__file__).resolve().parents[1]
DATA = ROOT / "data/sweep/mechanisms"
FILES = ["columns/break.png", "columns/replay/events.csv", "columns/transfer/test.csv",
         "gaps/data/bands.csv", "memory/rectangle/comparison.png", "entrance/checked.csv"]


def records(name):
    with (DATA / name).open() as f:
        return list(csv.DictReader(f))


def check(field=None):
    if not __debug__:
        raise ValueError("Run with assertions enabled")
    for row in (DATA / "SHA256SUMS").read_text().splitlines():
        digest, name = row.split("  ")
        assert hashlib.sha256((DATA / name).read_bytes()).hexdigest() == digest, name
    if field:
        for path in FILES:
            assert (DATA/Path(path).name).read_bytes() == (field/"data/short-sweep/mechanisms"/path).read_bytes()
    events = records("events.csv")
    js = (DATA / "events.js").read_text().split("window.sweepDepartures = ")[1]
    assert events == json.loads(js.strip().removesuffix(";"))
    assert [int(r["old"]) for r in events] == [4,5,6,4,4,5]
    assert [r["outgoing"] for r in events] == ["N","S","S","N","S","N"]
    sites = [(int(r["u"]),int(r["v"])) for r in events]
    assert sites[0] == sites[1] == sites[2] and sites[3] == sites[5]
    assert sites[4][0] == sites[3][0] and sites[3][1]-sites[4][1] == 49152
    edges = records("test.csv")
    assert len(edges) == 3109 and all(int(r["match"]) == int(r["n"]) == 1024 and r["ok"] == "1" for r in edges)
    assert len({(r["word"],int(r["distance"]) % 2,r["first_contacts"]) for r in edges}) == 4
    bands = [r for r in records("bands.csv") if r["group"].isdigit()]
    assert [int(r["group"]) for r in bands] == [2**j for j in range(7,24)]
    for r in bands:
        n = int(r["group"])
        assert int(r["max_span"])**2 <= 4*n
        assert 64*int(r["P"])**2 <= 9*n**3
        assert 2*int(r["fee"]) <= 3*n**2
    assert int(bands[-1]["hi"]) == 16777215 and int(bands[-1]["long"]) == 6342
    starts = records("checked.csv")
    assert sorted((int(r["reference"]),r["bits"]) for r in starts) == [(i,j) for i in range(5,33) for j in ("01","11")]
    assert all(int(r["G"]) == int(r["reference"])+1 for r in starts)
    assert all(int(r["period"]) == 80*int(r["reference"])-68 for r in starts)
    print("Checked six departures, 3,109 edge passages, 17 doubling bands and 56 prepared entrances.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--field",type=Path)
    check(parser.parse_args().field)
