# LRRRLRRLLRRRLRRL

![Twelve periods of the 564-move highway and one enlarged period](../../images/LRRRLRRL.png)

| From the blank start | Physical moves |
|---|---:|
| First periodic position | 9,528,886,230 |
| First periodic position and incoming heading | 9,528,886,231 |
| First periodic position, heading and read/write event | 9,528,886,481 |
| Least period | 564 |

Every 564 moves the ant travels four cells west and four north. The plate starts at (591, 1,636), facing west and reading 9.

**Rule determination. Repetition of a reported rule.** This is LRRRLRRL written twice. Repetition preserves the path of the eight-letter rule whose mirror Tim McNamara reported. We replayed the sixteen-letter word separately. [McNamara · board recheck for RLLLRLLR](https://github.com/timClicks/turmite-autoresearch/blob/a9dfa4db41fd804621538207b652c955bd8db982/experiments/archive/2026-10-late-highway-board-check/results/recheck/RLLLRLLR.csv#L2) · [Field Atlas · eight-letter proof](https://github.com/lcww1/turmite-field-atlas/blob/418d722c3c4c8c0fc264b9e171241bf27ced81c0/data/short-sweep/highways.csv#L46)

**Drawing and traversal. Both previously recorded.** A replay of yolandalml’s rule 1,206,673 from May 2020 gives this same 564-turn cycle up to reflection and phase. The Field Atlas published the exact trace for LRRRLRRL. The two atlas spellings differ in the colour read at 47 phases. Reducing the longer counter modulo eight recovers every short read. [Rule 1,206,673](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=1206673&fields=1023) · [Field Atlas trace](https://github.com/lcww1/turmite-field-atlas/blob/418d722c3c4c8c0fc264b9e171241bf27ced81c0/data/short-sweep/periods.csv#L10844-L11407) · [Other spelling](https://lcww1.github.io/turmite-highway-atlas/#LRRRLRRL)

**Why the path takes two repeats.** The same 80 edges recur two cells west and two north. The first 282 moves from the plate’s start displace the head by (−1, +3). The next 282 displace it by (−3, +1). In any 282 moves the ant takes 141 horizontal and 141 vertical steps, so both components must be odd. [Compare the two 564-move orders](https://lcww1.github.io/turmite-highway-atlas/shapes/f2295eb2e11e87a1b22b.html#comparison)

**Proof.** The blank replay checks propagation at move 9,528,889,344, works backwards to the last failed comparisons and certifies the first full event. [Physical trace](../../data/traces/LRRRLRRLLRRRLRRL.csv) · [Certificate](../../data/period-564/certificate.json) · [Reproduction](../../METHODS.md#the-80-edge-drawing)

[Open the illustrated record](https://lcww1.github.io/turmite-highway-atlas/#LRRRLRRLLRRRLRRL) · [Check coverage for this word](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LRRRLRRLLRRRLRRL)

<!-- claim-evidence -->
## Check the evidence

Find `LRRRLRRLLRRRLRRL/highway`, `LRRRLRRLLRRRLRRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRRRLRRLLRRRLRRL` in the evidence tables.

`python3 tools/evidence.py LRRRLRRLLRRRLRRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRRRLRRLLRRRLRRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRRRLRRLLRRRLRRL 564 -4 4 9528886481
```
<!-- /claim-evidence -->
