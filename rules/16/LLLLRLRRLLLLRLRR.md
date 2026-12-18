# LLLLRLRRLLLLRLRR

![Twelve repeats of the 996-move highway and one enlarged period](../../images/LLLLRLRR.png)

| From the blank start | Physical moves |
|---|---:|
| First periodic position | 607,738,416 |
| First periodic position and incoming heading | 607,738,417 |
| First periodic position, heading and read/write event | 607,738,676 |
| Least period | 996 |

Every 996 moves the ant advances four cells west and four north. The plate starts at (-452, 416), facing north and reading 0.

**Rule determination. Repetition of a reported rule.** This repeats LLLLRLRR twice. McNamara reported the mirror of the eight-letter rule. An independent blank replay verifies the doubled spelling and its physical colours. [McNamara · board recheck for RRRRLRLL](https://github.com/timClicks/turmite-autoresearch/blob/a9dfa4db41fd804621538207b652c955bd8db982/experiments/active/2026-11-late-highway-1e8-board-check/results/recheck_65536/RRRRLRLL.csv#L2) · [Field Atlas · eight-letter proof](https://github.com/lcww1/turmite-field-atlas/blob/418d722c3c4c8c0fc264b9e171241bf27ced81c0/data/short-sweep/highways.csv#L39)

**Drawing and traversal. Both previously recorded.** The Field Atlas published this exact 996-move trace for LLLLRLRR. McNamara also archived the mirrored turns. A replay of volunteer rule 17,772,335 from December 2020 reproduces the same order. The two spellings cover 148 edges per spatial repeat. The colour read differs at 370 phases of the period. [Published departures](https://github.com/lcww1/turmite-field-atlas/blob/418d722c3c4c8c0fc264b9e171241bf27ced81c0/data/short-sweep/periods.csv#L7442-L8437) · [Mirrored turns](https://github.com/timClicks/turmite-autoresearch/blob/a9dfa4db41fd804621538207b652c955bd8db982/experiments/archive/2026-10-highway-preconditions/results/seeds.tsv#L558) · [Volunteer 17,772,335](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=17772335&fields=1023) · [Other spelling](https://lcww1.github.io/turmite-highway-atlas/#LLLLRLRR)

**One cell, 20 departures.** Across three consecutive periods the ant leaves (-465, 422) 20 times. The resulting turn sequence is enough to identify exactly two compatible L-first spellings through length 16. [Inspect each departure](https://lcww1.github.io/turmite-highway-atlas/shapes/9ac987b02f0ff845bce5.html#departures)

**Proof.** Starting from blank, the verifier checks propagation at move 607,741,952, works back to the last failed comparisons and checks propagation again at the first full event. [Physical trace](../../data/traces/LLLLRLRRLLLLRLRR.csv) · [Certificate](../../data/period-996/certificate.json) · [Reproduction](../../METHODS.md#period-996)

[Open the illustrated record](https://lcww1.github.io/turmite-highway-atlas/#LLLLRLRRLLLLRLRR) · [Check coverage for this word](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLLLRLRRLLLLRLRR)

<!-- claim-evidence -->
## Check the evidence

Find `LLLLRLRRLLLLRLRR/highway`, `LLLLRLRRLLLLRLRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLLRLRRLLLLRLRR` in the evidence tables.

`python3 tools/evidence.py LLLLRLRRLLLLRLRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLLRLRRLLLLRLRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLLRLRRLLLLRLRR 996 -4 4 607738676
```
<!-- /claim-evidence -->
