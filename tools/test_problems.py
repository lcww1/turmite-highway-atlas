"""Check the historical register against the live evidence without any network access."""
import csv
import json
import shutil
import subprocess
import sys
import tempfile
import unittest
from collections import Counter
from itertools import product

from build_problems import DATA, ROOT, read


class RegisterTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.words = read(DATA / "short-rules.csv")
        cls.lookup = {r["rule"]: r for r in cls.words}

    def test_exact_cohort(self):
        universe = {"L" + "".join(s) for n in range(8) for s in product("LR", repeat=n)}
        base = read(DATA / "baseline.csv")
        self.assertEqual(len(base), len(universe))
        self.assertEqual({r["rule"] for r in base}, universe)
        self.assertEqual(len(self.lookup), len(self.words))
        self.assertEqual(set(self.lookup), {r["rule"] for r in base if r["status"] == "finite"})
        self.assertEqual(Counter(map(len, self.lookup)), {3: 2, 4: 2, 5: 10, 6: 16, 7: 45, 8: 82})
        self.assertEqual({r["rule"] for r in self.words if int(r["copies"]) > 1},
                         {"LRLLRL", "LRRLRR", "LRLLLRLL", "LRRRLRRR"})
        self.assertEqual(len({r["primitive_root"] for r in self.words}), 153)
        for r in self.words:
            root = r["primitive_root"]
            self.assertEqual(root * int(r["copies"]), r["rule"])
            self.assertIn(root, self.lookup)
            self.assertTrue(all(root != root[:n] * (len(root) // n) for n in range(1, len(root))))
            self.assertEqual(r["id"], "OP-01/" + r["rule"])

    def test_live_classifications(self):
        statuses = {r["rule"]: r["status"] for r in read("data/coverage/rules.csv") if int(r["length"]) <= 8}
        with (ROOT / "data/claims.csv").open() as f:
            claims = {r["claim_id"]: r["subject"] for r in csv.DictReader(f) if len(r["subject"]) <= 8}
        for r in self.words:
            self.assertEqual(claims[r["claim_id"]], r["rule"])
            self.assertEqual(r["current_status"], statuses[r["rule"]])
        self.assertEqual({r["rule"] for r in self.words if r["current_status"] == "finite"},
                         {w for w, status in statuses.items() if status == "finite"})
        for w in ["LLRR", "LLLLRRRR", "LRRLRLLR"]:
            self.assertNotIn(w, self.lookup)

    def test_clocks_have_literal_sources(self):
        original = read(DATA / "field-sweep.csv")
        studies = {}
        for r in self.words:
            if r["field_line"]:
                f = original[int(r["field_line"]) - 2]
                self.assertEqual((r["rule"], r["field_label"], r["field_moves"], r["field_stop"]),
                                 (f["rule"], f["final"], f["moves"], f["stop"]))
            else:
                self.assertGreater(int(r["copies"]), 1)
                self.assertFalse(r["field_moves"] or r["field_label"] or r["field_stop"])
            if r["followup_file"]:
                path = r["followup_file"]
                if path not in studies:
                    studies[path] = read(path)
                f = studies[path][int(r["followup_line"]) - 2]
                if path == "data/sweep/short-powers.csv":
                    self.assertEqual((r["rule"], r["followup_outcome"], r["followup_moves"], f["run"]),
                                     (f["rule"], "finite scan", f["stop"], "deep"))
                else:
                    self.assertEqual((r["rule"], r["followup_outcome"], r["followup_moves"]),
                                     (f["rule"], f["outcome"], f["moves"]))
        self.assertEqual(self.lookup["LRLRLRRL"]["followup_outcome"], "site limit")
        self.assertEqual(self.lookup["LRLRLRRL"]["followup_moves"], "7967981613824")

    def test_logarithmic(self):
        remaining = [r for r in self.words if r["current_status"] in ("finite", "report")]
        self.assertEqual(len(remaining), 148)
        self.assertEqual(len({r["primitive_root"] for r in remaining}), 144)
        for w in ("LLLLLRR", "LLLLRRL", "LLLRRLL"):
            row = self.lookup[w]
            self.assertEqual((row["baseline_status"], row["current_status"]), ("finite", "excluded"))
            self.assertEqual(row["return_claim_id"], w + "/deep_reads")

    def test_lllrr_only(self):
        row = self.lookup["LLLRR"]
        self.assertEqual(row["current_status"], "excluded")
        self.assertEqual(row["return_claim_id"], "LLLRR/deep_reads")
        self.assertEqual(row["baseline_status"], "finite")
        for other in ("LLRRL", "LLRRR", "LRRLL", "LRRRL"):
            self.assertEqual(self.lookup[other]["current_status"], "finite")

    def test_phase_observations_are_separate_from_period_scans(self):
        stops = {"LLLRR": 2**38, "LLRRL": 24_000_000_000_000, "LRRLL": 48_000_000_000_000}
        rows = read(DATA / "phase-runs.csv")
        self.assertEqual({r["rule"]: int(r["moves"]) for r in rows}, stops)
        for r in rows:
            row = self.lookup[r["rule"]]
            self.assertRegex(r["source"], r"^https://github\.com/lcww1/turmite-lean/blob/[a-f0-9]{40}/")
            self.assertEqual(row["followup_file"], "data/open-problems/phase-runs.csv")
            self.assertEqual(int(row["followup_moves"]), stops[r["rule"]])
            self.assertEqual(int(row["scan_clock"]), 2**34 + 128)
            self.assertEqual(int(row["onset_plus_period_gt"]), 2**34)
        for mirror in ("LLRRR", "LRRRL"):
            self.assertNotEqual(self.lookup[mirror]["followup_file"], "data/open-problems/phase-runs.csv")

    def test_scan_transfer(self):
        rows = [r for r in self.words if r["scan_claim_id"]]
        self.assertEqual(len(rows), 13)
        claims = {r["claim_id"]: r for r in read("data/claims.csv")}
        for r in rows:
            root = self.lookup[r["scan_root"]]
            self.assertEqual(r["scan_root"], r["primitive_root"])
            self.assertEqual(r["scan_clock"], root["scan_clock"])
            self.assertEqual(int(r["scan_clock"])-128, int(r["onset_plus_period_gt"]))
            self.assertEqual(int(r["period_cap"]), 2**34)
            self.assertEqual(claims[r["scan_claim_id"]]["value"], r["onset_plus_period_gt"])
            if r != root:
                self.assertFalse(r["followup_moves"] or r["field_moves"])

    def test_first_returns(self):
        claims = {r["claim_id"]:r for r in read("data/claims.csv")}
        rows = [r for r in self.words if r["return_claim_id"]]
        self.assertEqual(len(rows),20)
        for r in rows:
            self.assertIn(r["return_claim_id"],claims)
            if r["current_status"] == "excluded":
                self.assertEqual(claims[r["return_claim_id"]]["value"],"unbounded")
                continue
            for key in ("age_limsup","return_radius_limsup","period_factor","axis_span","diagonal_span"):
                self.assertEqual(r[key+"_ge"],claims[r["rule"]+"/"+key]["value"])
                self.assertEqual(r[key+"_ge"],self.lookup[r["primitive_root"]][key+"_ge"])
            self.assertEqual(r["current_status"],"finite")

    def test_induction(self):
        claims = {r["claim_id"]:r for r in read("data/claims.csv")}
        for word, row in self.lookup.items():
            root = row["primitive_root"]
            for r in (5,6,7):
                self.assertEqual(bool(row["window_radius"+str(r)]), root=="LRL")
            self.assertEqual(bool(row["period_min_mod2"]), root in ("LRL","LRLL","LLRRL"))
            if root=="LLRRL":
                for residue,value in [(0,"212"),(2,"110")]:
                    self.assertEqual(row["period_min_mod"+str(residue)],value)
                    self.assertEqual(claims[word+"/period_mod_"+str(residue)]["value"],value)
            if root=="LRL":
                self.assertEqual(row["axis_span_ge"],"7")
                self.assertEqual(row["return_radius_limsup_ge"],"7")
                self.assertEqual(claims[word+"/kernel_radius"]["value"],"4")
                for r,wait in ((5,"280"),(6,"105850"),(7,"3636021")):
                    self.assertEqual(row["window_radius"+str(r)],wait)
                    self.assertEqual(claims[word+"/return_window_"+str(r)]["value"],wait)
            if root in ("LRL","LRLL"):
                for residue,mult in ((0,2),(2,3)):
                    expected = str(mult*(66 if root=="LRL" else 58))
                    self.assertEqual(row["period_min_mod"+str(residue)],expected)
                    self.assertEqual(claims[word+"/period_mod_"+str(residue)]["value"],expected)

    def test_cap_seven(self):
        claims = {r["claim_id"]:r for r in read("data/claims.csv")}
        fields = {"last_entry_sites":16,"columns":6,"rows":5,"window":832,"old_sites":10,
                  "exact_radius_intervals":11,"period_factor":82,"fresh_entries":20,
                  "renewals_per_column_floor":7,"excess_prefix":13,"renewal_window":366,
                  "renewals_in_gap":8,"pre_entry_links":27,"pre_entry_boundary_links":23,
                  "long_lifetime_min":5,"long_per_column_max":6,"short_per_13_min":14,
                  "at_min_period_max":42,"prior_pairs":29,"next_cut_exits":16,"second_cut_exits":9,
                  "two_gap_min":9,"two_gap_stock16_min":12,"three_gap_min":12,"four_gap_min":13,
                  "peak6_read_offset_min":5,"pair_max_lifetime":2,"stock16_one_per_2_min":1,
                  "stock16_short2_per_13_min":59,"stock16_at_floor_exact2_per_13_min":31,
                  "exact2_per_column_max":24}
        for word,row in self.lookup.items():
            for key,n in fields.items():
                name = "cap7_"+key
                if word not in ("LRL","LRLLRL"):
                    self.assertFalse(row[name])
                    continue
                self.assertEqual(row[name],str(n))
                claim = claims[word+"/"+name]
                self.assertEqual(claim["value"],str(n))
                self.assertIn("if all sufficiently late",claim["assumptions"])
                if key.startswith("stock16_"):
                    self.assertIn("every late entrance has exactly 16", claim["assumptions"])
                if key=="stock16_at_floor_exact2_per_13_min":
                    self.assertIn("13U = 92D", claim["assumptions"])
                self.assertEqual(row["period_factor_ge"],"66")

    def test_period812_alternatives(self):
        common = ROOT / "data/family-24/period-812/common"
        output = subprocess.check_output([sys.executable, "-B", str(common / "verify.py")],
                                         text=True)
        self.assertIn("165 letters, 21 replacements, 279 primitive witnesses", output)
        with (common / "partial165.csv").open() as f:
            partial = {int(r["order"]): int(r["time"]) for r in csv.DictReader(f)}
        self.assertEqual(set(partial), set(range(280)) - {226})
        self.assertEqual([partial[i] for i in (96, 136, 206, 227)], [69239, 59207, 99275, 79095])
        for length in range(166, 192):
            self.assertRegex(output, rf"{length} letters, [0-9]+ replacements, 280 primitive witnesses")
        for length, changed in [(166, 20), (167, 19), (168, 18), (169, 17), (170, 16), (171, 13), (172, 11), (173, 11)]:
            self.assertIn(f"{length} letters, {changed} replacements, 280 primitive witnesses", output)
        for length, clock in [(173, 61161), (172, 98847), (171, 87483), (170, 74067), (169, 114673), (168, 74539),
                              (167, 95061), (166, 79865)]:
            with (common / f"words{length}.csv").open() as f:
                data = list(csv.DictReader(f))
            self.assertEqual([int(r["order"]) for r in data], list(range(280)))
            self.assertEqual(int(data[226]["time"]), clock)
            if length in (166, 167, 168, 169):
                clocks = {166: [123169, 95669, 79865, 47979],
                          167: [82479, 62849, 95061, 64707],
                          168: [91285, 71689, 74539, 50439],
                          169: [59061, 82659, 114673, 56319]}
                self.assertEqual([int(data[i]["time"]) for i in (96, 206, 226, 227)],
                                 clocks[length])
                self.assertEqual([int(data[i]["heading"]) for i in (96, 206, 226, 227)],
                                 [1, 1, 1, 3])

        self.assertIn("178 letters, 8 replacements, 280 primitive witnesses", output)
        short = (common / "short-kernel.txt").read_text().splitlines()
        names = [f"Short178x{i:03d}" for i in (86, 136, 176, 186, 216, 226, 227)]
        names += [f"Short{m}x206" for m in range(173, 182)] + ["Short178x206Alt"]
        names += [f"Short173x{i:03d}" for i in (86, 136, 146, 176, 186, 193, 216, 226, 227, 236)]
        names += [f"Short{m}x{i:03d}" for m in (171, 172) for i in (206, 216, 226)]
        names += [f"Short170x{i:03d}" for i in
                  (13, 86, 96, 113, 116, 136, 146, 176, 186, 193, 206, 207, 216, 226, 227, 236)]
        names += [f"Short{m}x{i:03d}" for m in (167, 168, 169) for i in
                  (13, 86, 96, 113, 116, 136, 146, 176, 186, 193, 196, 206, 207, 216, 226, 227, 236)]
        names += [f"Short166x{i:03d}" for i in
                  (13, 86, 96, 113, 116, 133, 135, 136, 146, 175, 176, 186, 193, 196, 206, 207, 216, 226, 227, 236)]
        names += [f"Short165x{i:03d}" for i in
                  (13, 46, 86, 96, 113, 116, 133, 135, 136, 146, 175, 176, 183, 186, 193, 196, 206, 207, 216, 227, 236)]
        names.extend(["Short168x175", "Short167x175", "Short167x133"])
        self.assertCountEqual([line for line in short if line.startswith("replaying ")],
                              ["replaying " + name for name in names])
        for name in names:
            self.assertTrue((common / (name + ".lean")).is_file())
        replay = (common / "kernel.txt").read_text().splitlines()
        self.assertEqual([line for line in replay if line.startswith("replaying ")],
                         [f"replaying Short182x{i:03d}" for i in (86, 176, 186, 206, 216, 226, 227)])

    def test_sweep_units(self):
        research = DATA / "research/sweeps"
        result = subprocess.check_output([sys.executable, "-B", str(research / "transfer.py")], text=True)
        self.assertEqual(len(result.splitlines()), 4)
        log = (research / "kernel.txt").read_text()
        self.assertNotIn("sorry", log)
        for name in ("RecordGaps", "Windows", "Sweeps"):
            self.assertIn("replaying " + name, log.splitlines())

    def test_first_exits_and_fresh_cuts(self):
        research = DATA / "research"
        for script, stamp in [("fresh.py", "coefficient 102 loss 301"),
                              ("reach.py", "coefficient 106 loss 317"),
                              ("sweeps/cap.py", "both prepared counterexamples checked"),
                              ("sweeps/handoff.py", "2 base release 2814373 checked")]:
            output = subprocess.check_output([sys.executable, "-B", str(research / script)], text=True)
            self.assertIn(stamp, output)
        self.assertEqual(self.lookup["LLRRL"]["period_factor_ge"], "106")
        log = (research / "sweeps/exits.txt").read_text()
        self.assertNotIn("sorry", log)
        self.assertIn("replaying Exits", log.splitlines())
        pair = (research / "sweeps/pair.txt").read_text()
        self.assertNotIn("sorry", pair)
        self.assertIn("replaying Pair", pair.splitlines())

    def test_three_level_retreat(self):
        research = DATA / "research"
        for script, output in [("seams.py", "seams.txt"), ("trips.py", "trips.csv"),
                               ("two.py", "two.txt"), ("columns.py", "columns.csv")]:
            result = subprocess.check_output([sys.executable, "-B", str(research / script)], text=True)
            self.assertEqual(result, (research / output).read_text())

    @unittest.skipUnless(shutil.which("c++"), "C++17 compiler unavailable")
    def test_four_level_retreat(self):
        research = DATA / "research"
        with tempfile.TemporaryDirectory() as folder:
            checker = folder + "/four"
            subprocess.run(["c++", "-std=c++17", "-O3", str(research / "four.cpp"),
                            "-o", checker], check=True)
            result = subprocess.check_output([checker], text=True)
            self.assertEqual(result, (research / "four.csv").read_text())
            control = subprocess.check_output([checker, "--control"], text=True)
            self.assertEqual(control.splitlines()[-1], "Control admits an opening at 3825 labels.")

    def test_research_runs(self):
        research = DATA / "research"
        with (research / "grids54.csv").open() as f:
            grids = list(csv.DictReader(f))
        self.assertEqual([r["grid"] for r in grids], [str(i) for i in range(1, 176)] + ["entry"])
        self.assertEqual([int(r["rights"]) for r in grids[:-1]], [983040*i for i in range(1, 176)])
        self.assertTrue(all(int(a["moves"]) < int(b["moves"]) for a, b in zip(grids, grids[1:])))
        self.assertEqual([int(grids[-1][k]) for k in ("rights", "moves", "x", "y", "heading")],
                         [172190464, 9352001986, -657, 679, 2])
        with (research / "four.csv").open() as f:
            rounds = list(csv.DictReader(f))
        self.assertEqual([int(r["labels"]) for r in rounds],
                         [36] + [int(r["labels"]) + int(r["added"]) for r in rounds[:-1]])
        self.assertEqual([int(rounds[-1][k]) for k in ("labels", "max_length", "added")],
                         [4149, 14, 0])

    def test_local_return_arguments(self):
        research = DATA / "research"
        for folder, name, message in [
            (research / "sweeps", "east.py", "corner moves 10 164 depth 14 handoff passed"),
            (research / "sweeps", "edge.py", "initial X = -187"),
            (research / "sweeps", "turns.py", "18 word 2 turns, at most 64 first reads"),
            (research / "sweeps", "switch.py", "S input cells 3457 of 8000"),
            (research / "sweeps", "tiles.py", "width 12 sites 79 moves 164"),
            (research / "sweeps", "stair.py", "accepted local sequences 1470"),
            (research / "sweeps", "dyad.py", "record 98303 98127975434"),
            (research, "ordered.py", "6,6,9066,132125,1"),
            (research, "waves.py", "303 connected histories checked"),
            (ROOT / "data/family-24/period-812/common", "tails226.py", "(110, (1, 3, 0)"),
        ]:
            with self.subTest(script=name):
                result = subprocess.check_output([sys.executable, "-B", name], cwd=folder, text=True)
                self.assertIn(message, result)

    def test_questions(self):
        problems = json.loads((DATA / "problems.json").read_text())
        self.assertTrue(all(p["sources"] and p["progress"] and p["known"] and p["scope"] and p["resolve"] for p in problems))
        questions = {p["id"]: p for p in problems}
        self.assertEqual(len(questions), len(problems))
        low = sorted(int(r["n"]) for r in read("data/single-right/exceptions/pending-low.csv"))
        self.assertEqual(len(low), 18)
        self.assertIn(", ".join(map(str, low[:-1])) + " and " + str(low[-1]), questions["OP-02"]["known"])
        self.assertEqual(len(read("data/single-right/exceptions/pending.csv")), 558)
        for word in {r["word"] for r in read("data/sweep/decisions/timings.csv")}:
            self.assertIn(word, questions["OP-06"]["scope"])


if __name__ == "__main__":
    unittest.main()
