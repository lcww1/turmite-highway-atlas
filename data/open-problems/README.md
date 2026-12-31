# Open-problem register

The [arbitrary-length theorem](https://github.com/lcww1/turmite-lean/tree/a6182cffaedc56688d76156540d62d51bbbc6fb7/studies/delayed) extends the 167 logarithmic blank walks to all valid finite seeds and poses and includes their reflections. The register counts literal L-first blank starts. It keeps rotations separate.

[Browse the register](https://lcww1.github.io/turmite-highway-atlas/open-problems.html) · [Read it on GitHub](../../OPEN_PROBLEMS.md) · [Download the 157 entries](short-rules.csv) · [Research questions](problems.json)

## Review of 31 December 2026

Nine exclusions leave 148 open spellings and 144 primitive roots. The register retains all 157 IDs and updates each live claim. Select **Settled** on the website or filter the CSV on `current_status=excluded`. [Proof scopes](https://lcww1.github.io/turmite-highway-atlas/coverage-notes.html#short-exclusions)

Of the 13 spellings in the onset calculator, 12 remain open. The [LRLL proof](https://github.com/lcww1/turmite-lean/tree/811ac1e2411f2076f6a18e8839c71d21b811fad8/studies/prepared-lrll) starts with one painted cell. Its path first differs from blank after move 18.

The [five-letter observations](phase-runs.csv) give physical stops from the [five-phase comparison](https://github.com/lcww1/turmite-lean/tree/41c63d555c02fd9a36d413032c216eb57f8af5b6/studies/five-phases) and the [longer LLRRL and LRRLL runs](https://github.com/lcww1/turmite-lean/tree/031e0adfe74ab3852f39f6e265264e25cd15580e/studies/before-read). Each row links to its original record. The comparison ran RRLLL and RLLLR directly, so the register leaves the follow-up clocks of their reflections LLRRR and LRRRL empty. These observations change neither the earlier mismatch tests nor the classification proofs.

## Testing a cap of seven

The `cap7_` fields apply only to LRL and LRLLRL **if all sufficiently late nonzero first returns have radius at most seven**. They are copied from [the conditional bounds table](../sweep/cap-seven.csv). Each field connects to an identically named key in [claims](../claims.csv). The source revision is pinned in [evidence](../evidence.csv). For repetitions the counts refer to colours projected modulo three.

Count only new writes used in a nonzero first read after a later crossing. The required mean per column is the base `renewals_per_column_floor` plus 1/`excess_prefix`, giving 92/13. A gap runs between successive last entrances. The `renewal_window` of 366 uses the new minimum of 16 active sites. The `pre_entry_links` include the `pre_entry_boundary_links` in the first column. Both count earlier excursions before the last entrance. These necessary conditions do not settle either rule.

* `long_lifetime_min` and `long_per_column_max` bound writes crossing five or more entrances by six per column. `short_per_13_min` is the complementary minimum per 13 columns averaged over a period. An individual block of 13 need not meet it.
* `at_min_period_max` caps the mean number of useful writes at 42 per column only if P = 82D. In general 12U + 398D ≤ 11P.
* `two_gap_min`, `three_gap_min` and `four_gap_min` count initial active sites used across each block. `two_gap_stock16_min` assumes only that the starting stock is 16.
* `peak6_read_offset_min` bounds the depth of an incoming read in a gap reaching six. `pair_max_lifetime` guarantees a read of that lifetime or shorter in each adjacent pair of gaps. In fact L₁ + 2L₂ ≥ D even with varying stock. `exact2_per_column_max` bounds the period mean of writes surviving exactly two crossings.
* `stock16_one_per_2_min` and `stock16_short2_per_13_min` require **constant stock 16**. The first counts one-entrance writes per two columns. The second counts one- and two-entrance writes together per 13. Only if 13U = 92D as well does `stock16_at_floor_exact2_per_13_min` force 31 exact twos per 13 columns. These rates are period averages.
* `prior_pairs` counts earlier vertical pairs in the entrance column. `next_cut_exits` and `second_cut_exits` count earlier westward exits one and two columns farther east.

* `last_entry_sites`, `columns` and `rows` are lower bounds on nonzero first reads and their coordinate projections after a sufficiently distant last entrance.
* `window` and `old_sites` give a distinct-site reuse minimum in any late block of that many departures. `exact_radius_intervals` is the number of consecutive last-crossing intervals forcing a read of exactly seven.
* `period_factor` is the conditional minimum period per unit of maximum absolute drift. The unconditional `period_factor_ge` stays 66 for both rules. The calculator tests the [nineteen-entry inequality](https://github.com/lcww1/turmite-field-atlas/tree/dffa023963f680c54703771746c6813aec3dae0e/data/short-sweep/induction/seven/entries/) together with displacement parity and the unit diagonal exclusion. A period that forces a wider return is not excluded by that fact alone.

## Finite period tests · 19 December

The [calculator](https://lcww1.github.io/turmite-highway-atlas/open-problems.html#short-bounds) retains 13 scan records. Twelve cases remain open. The later LLLRR theorem excludes all periods. For the four roots and their doubles the longest test starts at a retained checkpoint. Five slow phases use a shorter blank test. In the register CSV, `scan_root` identifies the walk supplying the evidence. Its `scan_clock` is T, and `onset_plus_period_gt` is the strict threshold T − 128 for periods through `period_cap`. The scan statement has its own `scan_claim_id`. The finite tests alone did not change any highway status. The original `claim_id` still refers to the classification.

[Scan records](../sweep/short-powers.csv) · [Full evidence](https://github.com/lcww1/turmite-field-atlas/tree/09baea6f83c2f6d53227904054b888265262aeba/data/short-sweep/short-powers) · [Lean proofs](https://github.com/lcww1/turmite-lean/tree/2f9e597075ba7234190c3e9b0aa0c8505f4b1632/studies/short-powers)

## The fixed cohort

The 18 December 2026 [coverage ledger](https://github.com/lcww1/turmite-highway-atlas/blob/f6f88dbe952448f16ad1278c4b4217b058c2c003/data/coverage/rules.csv) contains 255 L-first words of length one through eight. Of these, 56 had proved highways and 42 had exclusions. The register starts with **all 157** whose status was `finite`. There were no pending reports at these lengths. “Open” describes the reviewed evidence. No claim of worldwide priority is intended.

| Length | Open at the baseline | Primitive | Repeated |
|---:|---:|---:|---:|
| 1–2 | 0 | 0 | 0 |
| 3 | 2 | 2 | 0 |
| 4 | 2 | 2 | 0 |
| 5 | 10 | 10 | 0 |
| 6 | 16 | 14 | 2 |
| 7 | 45 | 45 | 0 |
| 8 | 82 | 80 | 2 |
| Total | 157 | 153 | 4 |

The shortest exact period of the spelling gives the primitive root. For example, `LRLLRL` is `LRL` twice. At each cell both words give the same turn on each successive departure, so the head paths agree from blank. Colour labels can differ. Changing the starting phase can change the path. No word is rotated, complemented or removed to form a shorter list.

## Read one row

* `id` is a permanent identifier such as `OP-01/LRL`. The literal `rule`, `length`, `primitive_root` and `copies` specify the word exactly. Every short start has one north-facing head at the origin of a blank, unbounded square lattice.
* `baseline_status` comes from [baseline.csv](baseline.csv), the rule and status columns of the pinned ledger through length eight in their original order. `current_status`, `claim_id` and `coverage_url` lead to the present [ledger](../coverage/rules.csv) and [claims](../claims.csv). A subsequently settled entry stays in this list. An exclusion answers only the translating-highway question.
* `field_label`, `field_moves` and `field_stop` are the literal row’s **final**, **moves** and **stop** fields from the [original short sweep](https://github.com/lcww1/turmite-field-atlas/blob/aea991f3d66e16c445067059428533c0f7121cac/data/short-sweep/rules.csv). [field-sweep.csv](field-sweep.csv) is a byte-for-byte copy. Its empirical labels describe a finite observation. Four repeated spellings have no original sweep row.
* `followup_outcome` and `followup_moves` select the largest physical stop recorded for that exact word among [checkpoint extensions](../sweep/short-powers.csv) for the four deep roots, [observations](../sweep/observations.csv), [follow-ups](../sweep/follow-up.csv), [replication](../sweep/replication.csv) and [five-letter observations](phase-runs.csv). `followup_file` is relative to the repository root. `field_line` and `followup_line` count the header as line 1. A blank means no applicable row.
* The site-limited stop of `LRLRLRRL` remains distinct from its [separate continuation](https://lcww1.github.io/turmite-field-atlas/studies/short-sweep/replication/#limit). For historical replays, extended-period windows, different detector limits and other stops, follow the coverage link. Never add clocks from independent runs or infer a universal onset bound from a stop.

## Update and verify

Use Python 3.12 or newer in the repository root. The two frozen inputs are hash-checked. No network or simulation is needed. After a coverage change, regenerate the coverage and claims first. Edit [problems.json](problems.json) to update a mathematical question with its review date, one-line progress summary, scope, evidence and resolution condition. Keep IDs stable and add links to resolutions.

```sh
python3 -B tools/build_problems.py
python3 -B tools/build_problems.py --check
python3 -B tools/test_problems.py
python3 -B tools/check_navigation.py
```

The builder produces [short-rules.csv](short-rules.csv), [OPEN_PROBLEMS.md](../../OPEN_PROBLEMS.md) and [open-problems.html](../../open-problems.html). For a separate browser check, run `python3 tools/test_pages.py` with Playwright and Chrome installed. The tests use local files and a temporary browser profile.

## Excursions

The [register](short-rules.csv) includes lower bounds on the limsup of nonzero read ages and first-return radii, a lower bound on the ratio of period to maximum absolute drift component, and minimum axial and diagonal spans. They use the [nine-root table](../sweep/excursions.csv). A literal power inherits the root bounds by projection of colours. A finite lower bound may hold on a highway. A blank field means no numerical entry from this study.

Join `return_claim_id` to [claims](../claims.csv) and [evidence](../evidence.csv). For the 12 open spellings in the calculator the keys are `age_limsup`, `return_radius_limsup`, `period_factor`, `axis_span` and `diagonal_span` after the word and slash. For [LLLRR](https://github.com/lcww1/turmite-lean/tree/9b4d631c229ab18913abc1131300162fc13b6da5/studies/lllrr) and seven other exclusions `deep_reads` records the stronger unbounded conclusion proved in Lean.

The fields `window_radius5`, `window_radius6` and `window_radius7` give lengths of consecutive departure windows guaranteed to contain a nonzero first return meeting that radius threshold. They correspond to the claims `return_window_5`, `return_window_6` and `return_window_7`. The `kernel_radius` claim is the separate, smaller bound verified in Lean. The fields `period_min_mod0` and `period_min_mod2` record necessary minimum periods for the two even residue classes modulo four. See claims `period_mod_0`, `period_mod_2` and `unit_diagonal`. An empty field indicates no entry from this calculation.
