"""Show one literal's claims, scope, sources and replay commands."""
import argparse
import csv
import hashlib
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]


def select(word):
    if word.startswith("892/") and word[4:].isdigit():
        with (ROOT / "data/family-24/period-892/fixed12.csv").open() as stream:
            word = next((r["rule"] for r in csv.DictReader(stream) if r["order"] == word[4:]), word)
    if word.startswith("972/") and word[4:].isdigit():
        with (ROOT / "data/family-24/period-972/fixed13.csv").open() as stream:
            word = next((r["rule"] for r in csv.DictReader(stream) if r["order"] == word[4:]), word)
    if word.startswith("1052/") and word[5:].isdigit():
        with (ROOT / "data/family-24/period-1052/fixed14.csv").open() as stream:
            word = next((r["rule"] for r in csv.DictReader(stream) if r["order"] == word[5:]), word)
    if word.startswith("1132/") and word[5:].isdigit():
        with (ROOT / "data/family-24/period-1132/fixed15.csv").open() as stream:
            word = next((r["rule"] for r in csv.DictReader(stream) if r["order"] == word[5:]), word)
    if word.startswith("1212/") and word[5:].isdigit():
        with (ROOT / "data/family-24/period-1212/fixed16.csv").open() as stream:
            word = next((r["rule"] for r in csv.DictReader(stream) if r["order"] == word[5:]), word)
    if word.startswith("1292/") and word[5:].isdigit():
        with (ROOT / "data/family-24/period-1292/fixed17.csv").open() as stream:
            word = next((r["rule"] for r in csv.DictReader(stream) if r["order"] == word[5:]), word)
    if word == "order206":
        with (ROOT / "data/family-24/period-812/fixed11.csv").open() as stream:
            word = next(r["rule"] for r in csv.DictReader(stream) if r["order"] == "206")
    with (ROOT / "data/claims.csv").open() as stream:
        claims = {r["claim_id"]: r for r in csv.DictReader(stream) if r["subject"] == word}
    if not claims:
        raise SystemExit("No entry for this exact spelling. Use an uppercase L-first word, order206, 892/265, 972/389, 1052/160, 1132/610, 1212/251 or 1292/14.")
    matches = {cid: [] for cid in claims}
    with (ROOT / "data/evidence.csv").open() as stream:
        for r in csv.DictReader(stream):
            if r["claim_id"] in claims:
                matches[r["claim_id"]].append(r)
    seen = set()
    for cid, claim in claims.items():
        print(f'\n{cid}  [{claim["start"]}]  {claim["assertion"]}  {claim["value"]}')
        if claim["assumptions"]:
            print(" ", claim["assumptions"])
        if not matches[cid]:
            raise SystemExit("Claim lacks evidence")
        for r in matches[cid]:
            path = r["path"]
            print(f'  {r["method"]} · {r["scope"]} · {r["availability"]}')
            if r["commit"]:
                base = f'https://github.com/{r["repo"]}/blob/{r["commit"]}/'
            else:
                base = ""
                if (path, r["sha256"]) not in seen:
                    if hashlib.sha256((ROOT / path).read_bytes()).hexdigest() != r["sha256"]:
                        raise SystemExit("Source hash differs for " + path)
                    seen.add((path, r["sha256"]))
            print("   ", base + path, r["locator"], r["declaration"])
            if r["audit_path"]:
                print("    Audit", base + r["audit_path"])
            if r["basis_claim_id"]:
                print("    Depends on", r["basis_claim_id"])
            if r["command"]:
                print("   ", r["command"])


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("word", help="literal word or order206")
    select(parser.parse_args().word)
