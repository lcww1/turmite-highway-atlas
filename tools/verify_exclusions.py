"""Reconstruct the exclusion roster and check its sources. No Lean build or network."""
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path

from extract_coverage import ROOT, collect_exclusions, rows

DATA = ROOT / "data/coverage"
PROOFS = DATA / "proofs"


def require(ok, detail):
    if not ok:
        raise ValueError(detail)


def check():
    sources = json.loads((DATA / "evidence/sources.json").read_text())
    used = set()

    def register(path, key):
        require(sha256(path.read_bytes()).hexdigest() == sources[key]["sha256"], key)
        used.add(key)
        return path

    original = collect_exclusions(PROOFS, register)
    require(used == {k for k in sources if k.startswith("proofs/")}, "missing input")
    expected = [tuple(map(str, row)) for row in sorted(set(original))]
    roster = list(rows(DATA / "evidence/non-highway-roster.csv"))
    require(expected == [tuple(r.values()) for r in roster], "roster rows or receipts differ")
    families = {r["rule"]: r["family"] for r in roster}
    require(all(families[r["rule"]] == r["family"] for r in roster), "family conflict")
    references = {}
    for r in rows(DATA / "rules.csv"):
        if r["roster_line"]:
            source = roster[int(r["roster_line"]) - 2]
            require(r["status"] == "excluded" and r["proof_basis"] == source["rule"]
                    and r["exclusion"] == source["family"], r["rule"])
            references[r["proof_basis"]] = r["exclusion"]
    require(references == families, "coverage and roster disagree")

    # Independent joins for overlapping and batched records.
    cohorts = {r["atlas_rule"]: r for r in rows(PROOFS / "phase-hunt/atlas-status-all.csv")}
    previous = list(rows(PROOFS / "remaining-squares/certification.csv"))
    recent = list(rows(PROOFS / "phase-hunt/circuits.csv"))
    for r in previous:
        w = r["atlas_rule"]
        require(cohorts[w]["prior_certificate_batch"] == "previous 1,149"
                and r["lean_accepted"] == r["nanoda_accepted"] == "1"
                and w in r["theorem"] and len(r["export_sha256"]) == 64, w)
    for r in recent:
        w = r["rule"]
        require(cohorts[w]["side_word_lean"] == r["lean_from_blank"] == "1"
                and r["nanoda_audited"] == "1", w)
    for items, key, field in [(previous, "atlas_rule", "prior_certificate_batch"),
                              (recent, "rule", "side_word_lean")]:
        value = "1" if field == "side_word_lean" else "previous 1,149"
        matches = {w for w, r in cohorts.items() if r[field] == value}
        require({r[key] for r in items} == matches and len(items) == len(matches), field)
    audits = {r["audit"]: r["sha256"] for r in rows(PROOFS / "east-complete/audit-index.csv")}
    for r in rows(PROOFS / "east-complete/certified-rules.csv"):
        require(audits[r["audit"]] == r["closure_sha256"], r["word"])
    for r in rows(PROOFS / "atlas-growth/certified-rules.csv"):
        w = r["rule"]
        length = int(r["opening_length"])
        require(r["opening"] == (w * (1 + length // len(w)))[:length], w)
    print(f"{len(used)} archived inputs matched. {len(roster):,} rows, "
          f"{len(families):,} distinct exclusions. {dict(Counter(families.values()))}")


if __name__ == "__main__":
    check()
