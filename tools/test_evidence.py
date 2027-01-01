"""Regression tests for claim boundaries and generated publication counts."""
import csv
from hashlib import sha256
import unittest
from collections import defaultdict
from pathlib import Path
from unittest.mock import patch

from build_coverage import products, LOG_WORDS, LOG_REV, DELAYED_REV, LOG_FAMILY, primitive
from build_coverage import EQUALITY_FAMILY, EQUALITY_REV, EQUALITY_WORDS
from build_coverage import HOMING_FAMILY, HOMING_REV, HOMING_WORDS
from build_coverage import FACE_WORDS, FACE_FAMILY, FACE_REV
from build_claims import Catalogue
from coverage_summary import ROOT, read
from verify_two import blank_walk, forward_ray_check


class EvidenceTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.claims = {row["claim_id"]: row for row in read("data/claims.csv")}
        cls.evidence = defaultdict(list)
        with (ROOT / "data/evidence.csv").open(newline="") as stream:
            for r in csv.DictReader(stream):
                cls.evidence[r["claim_id"]].append(r)

    def test_short_exclusions(self):
        for w in ("LRLRRR", "LLLLLRLL", "LLLLRLLL", "LRRRLLLR", "LLRRLRLL"):
            root = w + "/excluded"
            rows = self.evidence[root]
            self.assertEqual({r["method"] for r in rows}, {"lean", "blank-replay"} if w == "LRLRRR" else {"lean"})
            for row in rows:
                self.assertRegex(row["commit"], r"^[a-f0-9]{40}$")
                self.assertTrue(row["audit_path"] and row["command"])
            child = self.evidence[w * 2 + "/excluded"]
            self.assertEqual([(r["method"], r["basis_claim_id"]) for r in child], [("repetition", root)])
            for cid in (root, w * 2 + "/excluded"):
                self.assertEqual(bool(self.claims[cid]["assumptions"]), w == "LRLRRR")

    def test_lllrr_reflection(self):
        root = "LLLRR/excluded"
        for key, theorem in [("excluded", "blank_exclusion"), ("deep_reads", "blank_returns"),
                             ("radius_order", "logarithmic"), ("recurring_site", "recurring_site")]:
            cid = "LLLRR/" + key
            self.assertFalse(self.claims[cid]["assumptions"])
            proof = {row["repo"]: row for row in self.evidence[cid] if row["commit"] not in (LOG_REV, DELAYED_REV)}
            self.assertEqual(set(proof), {"lcww1/turmite-lean", "josh150/rrrll-finite-starts"})
            self.assertEqual(proof["lcww1/turmite-lean"]["declaration"],
                             "TurmiteLean.Highways.MillerMirror." + theorem)
            for row in proof.values():
                self.assertRegex(row["commit"], r"^[a-f0-9]{40}$")
                self.assertTrue(row["audit_path"] and row["command"])
        for k in (2, 3):
            child = self.evidence["LLLRR" * k + "/excluded"]
            self.assertEqual([(r["method"], r["basis_claim_id"]) for r in child], [("repetition", root)])

    def test_homing(self):
        rules = {r["rule"]: r for r in read("data/coverage/rules.csv")}
        # Use the pair inequalities independently of the prefix prices in Lean.
        def qualifies(word):
            left = [i for i, turn in enumerate(word) if turn == "R"]  # L in Miller's mirror
            if not left or len(left) % 2:
                return False
            pairs = list(zip(left[::2], left[1::2]))
            separate = all(j == i+1 and word[(j+1) % len(word)] == "L" for i, j in pairs)
            inside = 0
            for k, (i, j) in enumerate(pairs, 1):
                inside += j-i-1
                outside = j+1-2*k-inside
                if (9*outside <= 26*k if separate else outside <= 3*(inside+k)):
                    return False
            return True

        self.assertEqual(set(HOMING_WORDS), {w for w in rules if qualifies(w)})
        new = {w for w, r in rules.items() if r["exclusion"] == HOMING_FAMILY}
        self.assertEqual(len(new), 134)
        self.assertTrue(new <= HOMING_WORDS.keys())
        self.assertTrue(all(rules[w]["status"] == "excluded" for w in HOMING_WORDS))
        for w in new:
            self.assertEqual(rules[w]["proof_basis"], w)
            self.assertNotIn(w + "/inventory", self.claims)
            cid = w + "/excluded"
            self.assertEqual(self.claims[cid]["value"], HOMING_FAMILY)
            self.assertEqual(self.claims[cid]["start"], "blank")
            self.assertFalse(self.claims[cid]["assumptions"])
            records = self.evidence[cid]
            self.assertEqual(len(records), 2)
            proof, source = records
            self.assertEqual(proof["repo"], "lcww1/turmite-lean")
            self.assertEqual(proof["commit"], HOMING_REV)
            self.assertEqual(proof["path"], "studies/face-parity/atlas/AtlasLiteral.lean")
            self.assertEqual(proof["declaration"], "AtlasBridge.atlas_" + w)
            self.assertEqual(source["repo"], "josh150/homing-ants")
            self.assertEqual(source["commit"], "676973e9749ace20fe60731800acd8915ff425cd")
            self.assertEqual(source["declaration"], "WordAnt.distance_upper")
            self.assertEqual(source["locator"], "left side, " + HOMING_WORDS[w]["mirror"])
            for row in records:
                self.assertEqual(row["method"], "lean")
                self.assertTrue(row["audit_path"] and row["command"])
        for w, theta in (("LLLLLLLRLR", "9/10"), ("LLLLLRRLRR", "44/45")):
            self.assertIn(w, new)
            self.assertEqual(HOMING_WORDS[w]["theta"], theta)
            self.assertEqual(rules[w]["mc_long"], "100000000000")

    def test_homing_equality(self):
        rules = {r["rule"]: r for r in read("data/coverage/rules.csv")}

        def boundary(word):
            # In the L-first Atlas orientation R crosses. Count prices in eighteenths.
            if word.count("R") == 0 or word.count("R") % 2:
                return False
            odd, separate = False, True
            for i, letter in enumerate(word):
                if odd and (letter != "R" or word[(i + 1) % len(word)] != "L"):
                    separate = False
                odd ^= letter == "R"
            cost, equal = 0, False
            for i, letter in enumerate(word, 1):
                if letter == "R":
                    cost += 44 if separate else 45
                    odd = not odd
                elif odd:
                    cost += 72
                if cost > 18 * i:
                    return False
                equal |= cost == 18 * i
            return equal

        self.assertEqual(set(EQUALITY_WORDS), {w for w in rules if boundary(w)})
        new = {w for w, r in rules.items() if r["exclusion"] == EQUALITY_FAMILY}
        self.assertEqual(len(new), 70)
        self.assertTrue(new <= EQUALITY_WORDS.keys())
        for w in EQUALITY_WORDS:
            self.assertEqual(rules[w]["status"], "excluded")
            if w not in new:
                self.assertEqual(rules[w]["exclusion"], "even cyclic runs")
                continue
            self.assertEqual(rules[w]["proof_basis"], w)
            self.assertNotIn(w + "/inventory", self.claims)
            cid = w + "/excluded"
            self.assertEqual(self.claims[cid]["value"], EQUALITY_FAMILY)
            self.assertEqual(self.claims[cid]["start"], "blank")
            self.assertFalse(self.claims[cid]["assumptions"])
            proof, source = self.evidence[cid]
            self.assertEqual(proof["repo"], "lcww1/turmite-lean")
            self.assertEqual(proof["commit"], EQUALITY_REV)
            self.assertEqual(proof["path"], "studies/face-parity/equality/BoundaryCases.lean")
            self.assertEqual(proof["declaration"], "AtlasBridge.Boundary.atlas_" + w)
            self.assertEqual(source["repo"], "josh150/homing-ants")
            self.assertEqual(source["commit"], "676973e9749ace20fe60731800acd8915ff425cd")
            self.assertEqual(source["path"], "proof/AllFollow.lean")
            self.assertEqual(source["declaration"], "WordAnt.All.time_le_paid")
            self.assertEqual(source["locator"], "right rooms on the mirror " + EQUALITY_WORDS[w]["mirror"])
            for row in (proof, source):
                self.assertEqual(row["method"], "lean")
                self.assertTrue(row["audit_path"] and row["command"])
        self.assertEqual({w for w in new if rules[w]["mc_long"] == "100000000000"},
                         {"LLLLLLRLR", "LLLLLLRLRL"})

    def test_face_parity(self):
        rules = {r["rule"]: r for r in read("data/coverage/rules.csv")}
        self.assertEqual({w for w, r in rules.items() if r["exclusion"] == FACE_FAMILY},
                         set(FACE_WORDS))
        self.assertEqual(len(FACE_WORDS), 21)
        for w, row in FACE_WORDS.items():
            self.assertEqual(rules[w]["status"], "excluded")
            self.assertEqual(rules[w]["proof_basis"], w)
            self.assertNotIn(w + "/inventory", self.claims)
            # Independently check all phase budgets, including the final wrap.
            marked, balance, rate = False, 0, int(row["rate"])
            for turn in w:
                cost = (3 if marked else 4) if turn == "R" else (4 if marked else 0)
                balance += rate - 1 - rate * cost
                self.assertGreaterEqual(balance, 0, w)
                marked ^= turn == "R"
            self.assertFalse(marked)
            for key, value in (("excluded", FACE_FAMILY), ("home_frequency", f"1/{rate}")):
                cid = w + "/" + key
                self.assertEqual(self.claims[cid]["start"], "blank")
                self.assertEqual(self.claims[cid]["value"], value)
                self.assertFalse(self.claims[cid]["assumptions"])
                proof, = self.evidence[cid]
                self.assertEqual(proof["method"], "lean")
                self.assertEqual(proof["commit"], FACE_REV)
                self.assertEqual(proof["repo"], "lcww1/turmite-lean")
                self.assertEqual(proof["path"], "TurmiteLean/Highways/FaceParity/" + row["module"] + ".lean")
                self.assertEqual(proof["declaration"], row["theorem"])
                self.assertEqual(proof["command"], "python3 -B studies/face-parity/check.py")
        # Rotating L^10 RRLRR through its initial L run and reflecting yields a highway.
        self.assertIn("L" * 10 + "RRLRR", FACE_WORDS)
        self.assertEqual(rules["LLRLL" + "R" * 10]["period"], "18")

    def test_logarithmic(self):
        rules = {r["rule"]: r for r in read("data/coverage/rules.csv")}
        direct = {w for w, r in rules.items() if r["exclusion"] == LOG_FAMILY}
        self.assertEqual(len(direct), 102)
        self.assertEqual(len({primitive(w) for w in direct}), 99)
        self.assertTrue(direct <= LOG_WORDS.keys())
        self.assertEqual(len(LOG_WORDS), 167)
        self.assertNotIn("LLRRL", LOG_WORDS)
        for w, declarations in LOG_WORDS.items():
            self.assertEqual(rules[w]["status"], "excluded")
            if w not in direct and primitive(w) != "LLLRR":
                self.assertEqual(rules[w]["exclusion"], "even cyclic runs")
            checks = {"blank_radius_order" if w == "LLLRR" else "radius_order": "growth",
                      "deep_reads": "first_returns"}
            if w in direct:
                checks["excluded"] = "growth"
            for key, column in checks.items():
                cid = w + "/" + key
                self.assertEqual(self.claims[cid]["start"], "blank")
                self.assertFalse(self.claims[cid]["assumptions"])
                proof, = [r for r in self.evidence[cid] if r["commit"] == LOG_REV]
                self.assertEqual(proof["declaration"], declarations[column])
                self.assertEqual(proof["method"], "lean")
                self.assertEqual(proof["repo"], "lcww1/turmite-lean")
                self.assertEqual(proof["command"], "python3 -B studies/logarithmic/check.py")
                self.assertEqual(proof["path"], "studies/logarithmic/" +
                                 ("Ledger.lean" if column == "growth" else "ReturnLedger.lean"))
        self.assertEqual(self.claims["LLLRR/radius_order"]["start"], "any valid finite seed, any pose")

    def test_finite_seeds(self):
        import ast
        import re
        rows = [r for group in self.evidence.values() for r in group if r["commit"] == DELAYED_REV]
        self.assertEqual(len(rows), 4 * 167)
        fields = {"radius_order": "logarithmic", "recurring_site": "recurs",
                  "deep_reads": "returns", "excluded": "exclusion"}
        pairs = set()
        for row in rows:
            claim = self.claims[row["claim_id"]]
            self.assertEqual(claim["start"], "any valid finite seed, any pose")
            self.assertFalse(claim["assumptions"])
            self.assertEqual(row["declaration"], "TurmiteLean.Highways.Delayed.finite_start")
            self.assertEqual(row["path"], "studies/delayed/Family.lean")
            self.assertEqual(row["repo"], "lcww1/turmite-lean")
            match = re.fullmatch(r"b=true k=([0-9]+) ks=(\[[0-9, ]*\]) t=([0-9]+) Growth\.([a-z]+)",
                                 row["locator"])
            self.assertIsNotNone(match)
            k, ks, t, field = match.groups()
            runs = [int(k)] + ast.literal_eval(ks)
            word = "".join("L" * (3+n) + "RR" for n in runs) + "L" * int(t)
            self.assertEqual(word, claim["subject"])
            self.assertEqual(field, fields[claim["observable"].removeprefix("seeded_")])
            pairs.add((word, field))
        self.assertEqual(pairs, {(w, f) for w in LOG_WORDS for f in fields.values()})

    def test_four_edges(self):
        from build_coverage import EDGE_REV, EDGE_FAMILY, EDGE_WORD
        cid = EDGE_WORD + "/excluded"
        self.assertNotIn(EDGE_WORD + "/inventory", self.claims)
        self.assertEqual(self.claims[cid]["value"], EDGE_FAMILY)
        self.assertIn("Compiled Lean", self.claims[cid]["assumptions"])
        evidence = self.evidence[cid]
        self.assertEqual(len(evidence), 2)
        self.assertTrue(all(r["commit"] == EDGE_REV and r["repo"] == "lcww1/turmite-lean" for r in evidence))
        replay, = [r for r in evidence if r["method"] == "blank-replay"]
        proof, = [r for r in evidence if r["method"] == "lean"]
        self.assertTrue(replay["command"].endswith("--full"))
        self.assertIn("99999040109", replay["scope"])
        self.assertIn("Direct.test 4886402482 = true", proof["scope"])
        self.assertEqual(proof["declaration"], "TurmiteLean.Highways.Islands.Edge.Direct.no_highway")

    def test_evidence_hashes(self):
        hashes = {}
        for group in self.evidence.values():
            for row in group:
                if row["commit"]:
                    continue
                path = ROOT / row["path"]
                if path not in hashes:
                    hashes[path] = sha256(path.read_bytes()).hexdigest()
                self.assertEqual(row["sha256"], hashes[path], row["claim_id"])

    def test_overlap(self):
        self.assertEqual(self.claims.keys(), self.evidence.keys())
        methods = {r["method"] for r in self.evidence["LLLLRRLLR/highway"]}
        self.assertTrue({"archived-replay", "external-certificate"} <= methods)
        methods = {r["scope"] for r in self.evidence["LLRLLRLRRRRRLR/highway"]}
        self.assertTrue({"Prefix theorem", "Survey certificate"} <= methods)

    def test_scope(self):
        def has_lean(claim):
            return any(r["method"] == "lean" for r in self.evidence[claim])
        self.assertTrue(has_lean("LLRLLR/read_onset"))
        self.assertFalse(has_lean("LLRLLR/pose_onset"))
        self.assertTrue(has_lean("LLRR/excluded"))
        self.assertFalse(has_lean("LRRLRLLR/entrance"))
        rule = next(r["rule"] for r in read("data/family-24/period-812/fixed11.csv") if r["order"] == "206")
        self.assertEqual(self.claims[rule + "/entrance"]["value"], "61965")
        self.assertTrue(has_lean(rule + "/entrance"))
        self.assertFalse(has_lean(rule + "/read_onset"))
        self.assertEqual(self.claims[rule + "/read_onset"]["value"], "61718")
        gate = [r["basis_claim_id"] for r in self.evidence["LRRLRLLR/read_onset"] if r["method"] == "lean"]
        self.assertEqual(gate, ["LRRLRLLR/entrance"])
        self.assertEqual([self.claims["LRRRLLLRLR/" + k]["value"] for k in
                          ("first_wrong_read", "first_different_turn", "first_different_position")],
                         ["0", "12", "13"])

    def test_rejects_bad_entrance(self):
        self.assertEqual(forward_ray_check(*blank_walk("LLRLLR", 54)), "ray mismatch")
        self.assertEqual(forward_ray_check(*blank_walk("LLRLLR", 55)), "ok")

    def test_rejects_unknown_dependency(self):
        c = Catalogue()
        cid = c.add("LLR", "highway", "18 -1 -1")
        c.cite(cid, "repetition", "path", "coverage-notes.html", basis="absent")
        with self.assertRaisesRegex(ValueError, "Bad dependency"):
            c.validate()

    def test_count_drift(self):
        # Simulate a one-word error without touching any tracked files.
        rows = read("data/coverage/rules.csv")
        for row in rows:
            row["length"] = int(row["length"])
        notes = ROOT / "coverage-notes.html"
        original = notes.read_text()
        # Derive the expected count independently of the displayed text.
        outside = sum(r["status"] in {"external", "replay", "repetition"} for r in rows)
        wrong = original.replace(f"other {outside:,}", f"other {outside-1:,}")
        self.assertNotEqual(wrong, original)
        original_read = Path.read_text
        with patch.object(Path, "read_text", lambda p, **kw: wrong if p == notes else original_read(p, **kw)):
            self.assertEqual(products(rows)["coverage-notes.html"], original)


if __name__ == "__main__":
    unittest.main()
