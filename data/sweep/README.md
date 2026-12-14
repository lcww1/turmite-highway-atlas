# Four short highways, three longer ones and four square exclusions

[Illustrated proof sheet](https://lcww1.github.io/turmite-highway-atlas/sweep.html) · [49 short highways](https://lcww1.github.io/turmite-highway-atlas/short-proof-index.html) · [Coverage by word](https://lcww1.github.io/turmite-highway-atlas/coverage.html) · [Field study](https://lcww1.github.io/turmite-field-atlas/studies/short-sweep/two-trillion/)

The original [45 short proofs](../coverage/evidence/field-highways.csv) remain a dated reference. The [seven additions](certificates.csv) come from [one trillion moves](https://github.com/lcww1/turmite-field-atlas/tree/1506f68a20a89278f59c2d172ec7a8661a548bd4/data/short-sweep/trillion/late), [the next doubling](https://github.com/lcww1/turmite-field-atlas/tree/1506f68a20a89278f59c2d172ec7a8661a548bd4/data/short-sweep/two-trillion/forecast) and the [background-colour experiment](https://github.com/lcww1/turmite-field-atlas/tree/1506f68a20a89278f59c2d172ec7a8661a548bd4/data/short-sweep/two-trillion/families). Each row names a source under that revision’s `data/short-sweep/`. The coverage ledger records these as replay certificates. The main plate set and its 73-drawing index retain their own scope.

## From a blank walk to one period

The ant starts facing north. East and north are positive. The phase files give the cell, incoming heading (0 north, 1 east, 2 south, 3 west) and colour read immediately before each move. Phase zero is the first full event. The earlier path onset tracks positions alone, the pose adds heading and the full event adds colour. For the three longer runs, the source periods begin at the detection clock. Integer division by the period supplies the precise phase shift and signed number of translations back to full onset.

The verifier checks all 4,524 departures, including the join to the translated start. On a late repeat, every site is clear of the finite prelude. Its colour must equal the number of earlier departures there modulo the literal word length. Those departures comprise earlier phases at the same site and all phases lying a positive integer number of drift vectors ahead of it. This gives a separate check of the periodic reads. The pinned Field Atlas contains the blank replays, propagation checks and onset evidence needed to connect the stable pattern to the actual walk.

The seven proofs also settle six longer spellings through length 16. Repeating a word leaves every cell’s infinite turn sequence unchanged. Positions and headings therefore agree move by move. Full colour onsets are specific to a spelling.

## Other observations

[Physical stops](observations.csv) lists the three exits in the first follow-up, the 92 walks resumed for the second, 138 background-colour tests and 38 board repairs. These are separate from the historical clocks in the coverage ledger. In particular, `LLRRRLRR` stopped physically at 1,526,269,720,976. Its area at two trillion is an exact translation calculation. The labels compact, growing and slow describe finite measurements.

The [six-letter](https://github.com/lcww1/turmite-field-atlas/blob/1506f68a20a89278f59c2d172ec7a8661a548bd4/data/short-sweep/two-trillion/squares/PROOF.md), [eight-letter](https://github.com/lcww1/turmite-field-atlas/blob/1506f68a20a89278f59c2d172ec7a8661a548bd4/data/short-sweep/trillion/square/PROOF.md) and [twelve-letter](https://github.com/lcww1/turmite-field-atlas/blob/1506f68a20a89278f59c2d172ec7a8661a548bd4/data/short-sweep/two-trillion/crosscheck/PROOF.md) expanding squares exclude eventual translation for those words and two repeated spellings. An ultimately translating path would have only linearly many visited cells in a box of side O(n) along the block sequence. These squares have quadratically many there. The proofs use finite computations and written inductions. [Lean checks their shared geometry](https://github.com/lcww1/turmite-lean/blob/6254776975736038c92a657c4c858a9938028877/docs/ExpandingStrips.md). Prepared starts are outside the blank ledger.

## What the eight-trillion follow-up adds

[The sixteen-letter proof](https://github.com/lcww1/turmite-lean/tree/b778a82591a37b917489a9938c323fc2fde68c0d/studies/eight-trillion/sixteen) settles `LRLLLLLLLLLLLLRL`, previously recorded only through a finite search. The [twelve-letter proof](https://github.com/lcww1/turmite-lean/tree/b778a82591a37b917489a9938c323fc2fde68c0d/studies/eight-trillion/twelve) now includes the entire approach from blank. In total four distinct words and two repeated spellings in this supplement exclude a highway.

[Follow-up checkpoints](follow-up.csv) contain 183 rows for 155 words. These are the 44 new depth endpoints, 115 census observations, two extended waits and 22 square controls within the length limit. The census includes earlier measurements. A control can occur after the sufficient entrance used by a proof. The last column locates the exact source row under [the study folder](https://github.com/lcww1/turmite-field-atlas/tree/76131091b5aac8055859e7e30ff68fbef38f8d1f/data/short-sweep/eight-trillion/). Earlier clocks remain in [observations.csv](observations.csv). The [83 templates](https://github.com/lcww1/turmite-field-atlas/blob/76131091b5aac8055859e7e30ff68fbef38f8d1f/data/short-sweep/eight-trillion/squares/data/entrances.csv) include lengths beyond the ledger.

[Entry trials](entry.csv) gives the outcomes for all 384 longer words. The 115 unresolved rows have empty period, displacement and onset fields. Two target entries preceded the one-billion checkpoint. None of the 187 eligible walks entered the target afterwards. See the [trial design](https://github.com/lcww1/turmite-field-atlas/blob/76131091b5aac8055859e7e30ff68fbef38f8d1f/data/short-sweep/eight-trillion/entry/REGISTRATION.md), [all raw outcomes](https://github.com/lcww1/turmite-field-atlas/blob/76131091b5aac8055859e7e30ff68fbef38f8d1f/data/short-sweep/eight-trillion/entry/outcomes.csv), [selected witnesses](https://github.com/lcww1/turmite-field-atlas/blob/76131091b5aac8055859e7e30ff68fbef38f8d1f/data/short-sweep/eight-trillion/entry/exits.md) and [independent check of trial 21-3](https://github.com/lcww1/turmite-field-atlas/blob/76131091b5aac8055859e7e30ff68fbef38f8d1f/data/short-sweep/eight-trillion/entry/long-period/README.md). The [infinite highway construction](https://github.com/lcww1/turmite-lean/tree/b778a82591a37b917489a9938c323fc2fde68c0d/studies/eight-trillion/highway) uses prepared starts. The 35-letter trials and those prepared examples contribute zero rows to the length 1–16 blank ledger.

## Reproduce

From the Highway Atlas root run the following checks with Python 3.11 or later. The last two commands take a Field Atlas checkout at `76131091b5aac8055859e7e30ff68fbef38f8d1f`. From the eight-trillion study folder run `python3 -B verify.py` for its portable numerical checks.

```sh
python3 -B tools/verify_sweep.py
python3 -B tools/build_coverage.py --check
python3 -B tools/build_short_highways.py --check
python3 -B tools/verify_sweep.py --field ../turmite-field-atlas
python3 -B tools/build_short_highways.py --field ../turmite-field-atlas --check
```

Run `python3 -B verify_all.py` in the Field Atlas directory `data/short-sweep/two-trillion` for the study checks. See the individual studies for long replay requirements and the [archive comparison](https://github.com/lcww1/turmite-field-atlas/tree/1506f68a20a89278f59c2d172ec7a8661a548bd4/data/short-sweep/two-trillion/archive) for attribution and selection limits. Inclusion here makes no priority claim.
