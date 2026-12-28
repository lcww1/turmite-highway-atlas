# Short-rule sweep and longer follow-ups

## Induction for LRL · 19 December

[Kernel proof](https://github.com/lcww1/turmite-lean/tree/2779a226f0f28e9bf6b8808dbb653abec9602576/studies/radius-induction) · [Full searches and window estimates](https://github.com/lcww1/turmite-field-atlas/tree/147e2eec8321b9fa45142febbe35d222470864c1/data/short-sweep/induction) · [First radius-seven trip](https://lcww1.github.io/turmite-field-atlas/studies/short-sweep/returns/#LRL-first)

Lean proves the induction and face-parity reduction and the unconditional radius-four result. External computations and boundary estimates give three uniform guarantees for LRL and LRLLRL. Every 280 blank moves include a nonzero read after reaching radius at least five. Every 105,850 include one of radius at least six and every 3,636,021 include one of radius at least seven. The preceding departure can predate the window.

[An eventual cap of seven](https://github.com/lcww1/turmite-field-atlas/tree/8b3bad8f5ebdf4bbe2e66519284086d2a0e702f8/data/short-sweep/induction/seven) would require the [conditions in this table](cap-seven.csv), including at least 16 earlier writes in six columns and five rows at every distant last crossing. The [Lean overlap theorem](https://github.com/lcww1/turmite-lean/tree/c04afa13fc5f8e907878cbaa4b2f49c402aeba80/studies/radius-induction/Supply.lean) uses two external premises. The [replacement calculation](https://github.com/lcww1/turmite-field-atlas/tree/8b3bad8f5ebdf4bbe2e66519284086d2a0e702f8/data/short-sweep/induction/seven/renewal) requires at least 7D + ⌈D/13⌉ useful new writes per period advancing D columns. A gap starts at a final entrance and ends just before the next one. The [lifetime test](https://github.com/lcww1/turmite-field-atlas/tree/8b3bad8f5ebdf4bbe2e66519284086d2a0e702f8/data/short-sweep/induction/seven/renewal/upper) limits useful writes lasting at least five entrances to 6D, forcing at least 14D/13 shorter ones. The [short lifetime analysis](https://github.com/lcww1/turmite-field-atlas/tree/8b3bad8f5ebdf4bbe2e66519284086d2a0e702f8/data/short-sweep/induction/seven/renewal/upper/short) requires at least 59D/13 one- or two-entrance writes if the stock stays at 16. The period factor of 82 is conditional. The earlier factor of 66 applies without the cap. Unbounded ages remain open.

## Returns and memory · 19 December

[All-time bounds](excursions.csv) · [Inspect nine trips](https://lcww1.github.io/turmite-field-atlas/studies/short-sweep/returns/) · [Proofs and finite search verifiers](https://github.com/lcww1/turmite-field-atlas/tree/75aff53b9795bb621ce105aba3042bdce81aaa0a/data/short-sweep/excursions) · [Lean criteria and four unbounded examples](https://github.com/lcww1/turmite-lean/tree/ab58e739d766bbda5ca7f40041e936fc698af038/studies/return-excursions)

For the nine roots and their literal powers, the age and radius bounds hold infinitely often at distinct cells. A slice gives the number of new columns needed to force one such first return. The witnesses for age and radius may differ. The first K entries into a blank half-plane must return, if made. This forces a period factor 4K + 2 for any hypothetical highway. Span measures the difference between the extreme values, using x or y for the axis test and x + y or x − y for the diagonal test.

## Finite period tests · 19 December

The [calculator](https://lcww1.github.io/turmite-highway-atlas/open-problems.html#short-bounds) retains 13 scan records. Twelve cases remain open. The later LLLRR theorem excludes all periods. For the four roots and their doubles the longest test starts at a retained checkpoint. Five slow phases use a shorter blank test. In the register CSV, `scan_root` identifies the walk supplying the evidence. Its `scan_clock` is T, and `onset_plus_period_gt` is the strict threshold T − 128 for periods through `period_cap`. The scan statement has its own `scan_claim_id`. The finite tests alone did not change any highway status. The original `claim_id` still refers to the classification.

[Scan records](short-powers.csv) · [Full evidence](https://github.com/lcww1/turmite-field-atlas/tree/09baea6f83c2f6d53227904054b888265262aeba/data/short-sweep/short-powers) · [Lean proofs](https://github.com/lcww1/turmite-lean/tree/2f9e597075ba7234190c3e9b0aa0c8505f4b1632/studies/short-powers)

[Five short exclusions · 19 December](https://lcww1.github.io/turmite-highway-atlas/coverage-notes.html#short-exclusions) include four Lean proofs from blank and the externally checked entrance for `LRLRRR`. The original sweep labels and clocks remain unchanged.

[**Prediction, memory and five proofs · 17 December**](https://lcww1.github.io/turmite-highway-atlas/sweep-decisions.html) · [Last-turn comparisons](https://lcww1.github.io/turmite-highway-atlas/sweep-switches.html) · [Complete evidence](https://github.com/lcww1/turmite-field-atlas/tree/aba673f8d781bb1646cca7c53b756be6e2bac657/data/short-sweep/decisions) · [Lean](https://github.com/lcww1/turmite-lean/tree/b540e60e23b4f4d7cb036508c5cb5b643829d8e8/studies/short-sweep/decisions)

The [decisions folder](decisions/) contains the records behind the clock and switch explorers. The 304 blank starts and 265 edited contexts are distinct. Run `python3 -B tools/sweep_decisions.py` from the repository root to verify the published data. Pass `--field /path/to/turmite-field-atlas` to compare against the complete study.

[**Read the illustrated update**](https://lcww1.github.io/turmite-highway-atlas/sweep-results.html) · [Formal results](https://github.com/lcww1/turmite-lean/tree/c4ed13bae311e7c92715c306a3c8eda235ba4492/studies/short-sweep/advance) · [Measured evidence](https://github.com/lcww1/turmite-field-atlas/tree/4cd95bac23cceff39930fbfdaf13c739da95187b/data/short-sweep/advance) · [Offline study](https://github.com/lcww1/turmite-field-atlas/releases/tag/sweep-advance-20261216)

The [advance folder](advance/) holds the two interactive views, five figures and selected tables. The [earlier 32 prefix records](advance/blank.csv) resolve one highway and 31 expanding paths among previously open coverage entries. The [schedule checks and the period-232 source](https://github.com/lcww1/turmite-field-atlas/tree/4cd95bac23cceff39930fbfdaf13c739da95187b/data/short-sweep/prefix) are in the Field Atlas. The 144 later starts have separate [frozen scores](advance/scores.csv). Neither group changes the count of 50 highways in 236 short words.

Run the checks from the repository root with Python 3.11 or newer. To compare the public explorers and tables with the full study, supply a checkout of turmite-field-atlas containing the [pinned evidence](https://github.com/lcww1/turmite-field-atlas/tree/4cd95bac23cceff39930fbfdaf13c739da95187b/data/short-sweep). The only changes to the offline explorers are navigation links for the website. Add --write with --field to rebuild those assets.

~~~sh
python3 -B tools/sweep_advance.py
python3 -B tools/sweep_advance.py --field ../turmite-field-atlas
python3 -B tools/verify_sweep.py
python3 -B tools/verify_exceptions.py
python3 -B tools/build_coverage.py --check
python3 -B tools/check_navigation.py
~~~

## Five short highways, three longer ones and seven square exclusions

[Illustrated proof sheet](https://lcww1.github.io/turmite-highway-atlas/sweep.html) · [50 short highways](https://lcww1.github.io/turmite-highway-atlas/short-proof-index.html) · [Coverage by word](https://lcww1.github.io/turmite-highway-atlas/coverage.html) · [Field study](https://lcww1.github.io/turmite-field-atlas/studies/short-sweep/two-trillion/)

The original [45 short proofs](../coverage/evidence/field-highways.csv) remain a dated reference. The [first seven additions by date](certificates.csv) come from [one trillion moves](https://github.com/lcww1/turmite-field-atlas/tree/1506f68a20a89278f59c2d172ec7a8661a548bd4/data/short-sweep/trillion/late), [the next doubling](https://github.com/lcww1/turmite-field-atlas/tree/1506f68a20a89278f59c2d172ec7a8661a548bd4/data/short-sweep/two-trillion/forecast) and the [background-colour experiment](https://github.com/lcww1/turmite-field-atlas/tree/1506f68a20a89278f59c2d172ec7a8661a548bd4/data/short-sweep/two-trillion/families). Their source paths refer to that revision’s `data/short-sweep/`. The later addition, [LRRLRLLR](LRRLRLLR.csv), comes from the [69 held-back phases](https://github.com/lcww1/turmite-field-atlas/tree/903c2f787572c5910269fe02a933e511c33c0910/data/short-sweep/replication/reserve). Its independent blank replay matched the entire field at three checkpoints. The [onset proof](https://github.com/lcww1/turmite-field-atlas/tree/903c2f787572c5910269fe02a933e511c33c0910/data/short-sweep/replication/exit) recovers the first repeating position from the last mismatch. The [Lean result](https://github.com/lcww1/turmite-lean/tree/311e11f12348f532ba13474dce2472d72ba96df5/studies/short-sweep/exit) assumes the recorded entrance conditions.

## How to read the latest results

- [Physical observations](replication.csv) include the 69 stops and 29 gap-four phases, including controls. The site limit remained in the primary ledger even after a separate continuation. Results obtained by exact continuation are in the [Field Atlas](https://lcww1.github.io/turmite-field-atlas/studies/short-sweep/replication/).
- [Three further square inductions](https://github.com/lcww1/turmite-field-atlas/tree/903c2f787572c5910269fe02a933e511c33c0910/data/short-sweep/replication/gap-four/SQUARE.md) rule out translating tails. The listed clocks on the proof sheet refer to the written constructions. The [two Lean proofs](https://github.com/lcww1/turmite-lean/tree/311e11f12348f532ba13474dce2472d72ba96df5/studies/short-sweep/squares) use earlier sufficient entrances.
- [Prepared routes](seeded/) explain the exponential lower bound on cyclic turn orders. The [preceding finite inventory](inventory/) describes the earlier graph of 79,546 orders. Its open question about infinity is resolved by the later construction. Counts of prepared paths never enter the blank-start totals. [Compare three giant paths](inventory/Giants.md).
- [Single-right measurements](single-right/) include 59 numerical checks, all lengths 7 through 65. The [two formal lists](https://github.com/lcww1/turmite-lean/tree/311e11f12348f532ba13474dce2472d72ba96df5/studies/short-sweep/classification) left 34 obligations below 65. The [current proof](https://github.com/lcww1/turmite-lean/tree/c4ed13bae311e7c92715c306a3c8eda235ba4492/studies/short-sweep/advance/nine) leaves 31. The exact clock of a sufficient entrance can be later than the onset.

The [interactive explorer](https://lcww1.github.io/turmite-highway-atlas/data/sweep/seeded/explorer.html) and the [proof guide](https://github.com/lcww1/turmite-lean/tree/311e11f12348f532ba13474dce2472d72ba96df5/studies/short-sweep) use opposite initial headings, related by a rotation through 180 degrees.

## From a blank walk to one period

The ant starts facing north. East and north are positive. The phase files give the cell, incoming heading (0 north, 1 east, 2 south, 3 west) and colour read immediately before each move. Phase zero is the first full event. The earlier path onset tracks positions alone, the pose adds heading and the full event adds colour. For the three longer runs, the source periods begin at the detection clock. Integer division by the period supplies the precise phase shift and signed number of translations back to full onset.

The verifier checks all 6,104 departures, including the join to the translated start. On a late repeat, every site is clear of the finite prelude. Its colour must equal the number of earlier departures there modulo the literal word length. Those departures comprise earlier phases at the same site and all phases lying a positive integer number of drift vectors ahead of it. This gives a separate check of the periodic reads. The pinned Field Atlas contains the blank replays, propagation checks and onset evidence needed to connect the stable pattern to the actual walk.

The eight proofs also settle seven longer spellings through length 16. Repeating a word leaves every cell’s infinite turn sequence unchanged. Positions and headings therefore agree move by move. Full colour onsets are specific to a spelling.

## Other observations

[Physical stops](observations.csv) lists the three exits in the first follow-up, the 92 walks resumed for the second, 138 background-colour tests and 38 board repairs. These are separate from the historical clocks in the coverage ledger. In particular, `LLRRRLRR` stopped physically at 1,526,269,720,976. Its area at two trillion is an exact translation calculation. The labels compact, growing and slow describe finite measurements.

The [six-letter](https://github.com/lcww1/turmite-field-atlas/blob/1506f68a20a89278f59c2d172ec7a8661a548bd4/data/short-sweep/two-trillion/squares/PROOF.md), [eight-letter](https://github.com/lcww1/turmite-field-atlas/blob/1506f68a20a89278f59c2d172ec7a8661a548bd4/data/short-sweep/trillion/square/PROOF.md) and [twelve-letter](https://github.com/lcww1/turmite-field-atlas/blob/1506f68a20a89278f59c2d172ec7a8661a548bd4/data/short-sweep/two-trillion/crosscheck/PROOF.md) expanding squares exclude eventual translation for those words and two repeated spellings. An ultimately translating path would have only linearly many visited cells in a box of side O(n) along the block sequence. These squares have quadratically many there. The proofs use finite computations and written inductions. [Lean checks their shared geometry](https://github.com/lcww1/turmite-lean/blob/6254776975736038c92a657c4c858a9938028877/docs/ExpandingStrips.md). Prepared starts are outside the blank ledger.

## What the eight-trillion follow-up adds

[The sixteen-letter proof](https://github.com/lcww1/turmite-lean/tree/b778a82591a37b917489a9938c323fc2fde68c0d/studies/eight-trillion/sixteen) settles `LRLLLLLLLLLLLLRL`, previously recorded only through a finite search. The [twelve-letter proof](https://github.com/lcww1/turmite-lean/tree/b778a82591a37b917489a9938c323fc2fde68c0d/studies/eight-trillion/twelve) now includes the entire approach from blank. That study and the earlier ones gave four exclusions and two repeated spellings before the three gap-four proofs.

[Follow-up checkpoints](follow-up.csv) contain 183 rows for 155 words. These are the 44 new depth endpoints, 115 census observations, two extended waits and 22 square controls within the length limit. The census includes earlier measurements. A control can occur after the sufficient entrance used by a proof. The last column locates the exact source row under [the study folder](https://github.com/lcww1/turmite-field-atlas/tree/903c2f787572c5910269fe02a933e511c33c0910/data/short-sweep/eight-trillion/). Earlier clocks remain in [observations.csv](observations.csv). The [83 templates](https://github.com/lcww1/turmite-field-atlas/blob/903c2f787572c5910269fe02a933e511c33c0910/data/short-sweep/eight-trillion/squares/data/entrances.csv) include lengths beyond the ledger.

[Entry trials](entry.csv) gives the outcomes for all 384 longer words. The 115 unresolved rows have empty period, displacement and onset fields. Two target entries preceded the one-billion checkpoint. None of the 187 eligible walks entered the target afterwards. See the [trial design](https://github.com/lcww1/turmite-field-atlas/blob/903c2f787572c5910269fe02a933e511c33c0910/data/short-sweep/eight-trillion/entry/REGISTRATION.md), [all raw outcomes](https://github.com/lcww1/turmite-field-atlas/blob/903c2f787572c5910269fe02a933e511c33c0910/data/short-sweep/eight-trillion/entry/outcomes.csv), [selected witnesses](https://github.com/lcww1/turmite-field-atlas/blob/903c2f787572c5910269fe02a933e511c33c0910/data/short-sweep/eight-trillion/entry/exits.md) and [independent check of trial 21-3](https://github.com/lcww1/turmite-field-atlas/blob/903c2f787572c5910269fe02a933e511c33c0910/data/short-sweep/eight-trillion/entry/long-period/README.md). The [infinite highway construction](https://github.com/lcww1/turmite-lean/tree/b778a82591a37b917489a9938c323fc2fde68c0d/studies/eight-trillion/highway) uses prepared starts. The 35-letter trials and those prepared examples contribute zero rows to the length 1–16 blank ledger.

## Reproduce

From the Highway Atlas root run the following checks with Python 3.11 or later. The last two commands take a Field Atlas checkout at `903c2f787572c5910269fe02a933e511c33c0910`. From the eight-trillion study folder run `python3 -B verify.py` for its portable numerical checks.

```sh
python3 -B tools/verify_sweep.py
(cd data/sweep/seeded && bash verify.sh)
(cd data/sweep/single-right && python3 -B check.py)
python3 -B tools/build_coverage.py --check
python3 -B tools/build_short_highways.py --check
python3 -B tools/verify_sweep.py --field ../turmite-field-atlas
python3 -B tools/build_short_highways.py --field ../turmite-field-atlas --check
```

Run `python3 -B verify_all.py` in the Field Atlas directory `data/short-sweep/two-trillion` for the study checks. See the individual studies for long replay requirements and the [archive comparison](https://github.com/lcww1/turmite-field-atlas/tree/1506f68a20a89278f59c2d172ec7a8661a548bd4/data/short-sweep/two-trillion/archive) for attribution and selection limits. Inclusion here makes no priority claim.
