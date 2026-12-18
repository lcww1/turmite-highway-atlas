# LLLLRRLRLLLLRRLR

![Twelve repeats of the 922-move highway and one enlarged period](../../images/LLLLRRLR.png)

| From the blank start | Physical moves |
|---|---:|
| First periodic position | 2,734,106,009 |
| First periodic position and incoming heading | 2,734,106,010 |
| First periodic position, heading and read/write event | 2,734,106,018 |
| Least period | 922 |

Every 922 moves the ant advances one cell west and five north. The plate starts at (211, 957), facing north and reading 1.

**Rule determination. Repetition of a reported rule.** This repeats LLLLRRLR twice. McNamara reported the mirror of the eight-letter rule. An independent blank replay verifies the doubled spelling and its physical colours. [McNamara · board recheck for RRRRLLRL](https://github.com/timClicks/turmite-autoresearch/blob/a9dfa4db41fd804621538207b652c955bd8db982/experiments/archive/2026-10-late-highway-board-check/results/recheck/RRRRLLRL.csv#L2) · [Field Atlas · eight-letter proof](https://github.com/lcww1/turmite-field-atlas/blob/418d722c3c4c8c0fc264b9e171241bf27ced81c0/data/short-sweep/highways.csv#L43)

**Drawing and traversal. Both previously recorded.** The Field Atlas published this exact 922-move trace for LLLLRRLR. The two spellings cover 128 edges per spatial repeat. The colour read differs at 320 phases of the period. [Published departures](https://github.com/lcww1/turmite-field-atlas/blob/418d722c3c4c8c0fc264b9e171241bf27ced81c0/data/short-sweep/periods.csv#L9194-L10115) · [Other spelling](https://lcww1.github.io/turmite-highway-atlas/#LLLLRRLR)

**One cell, 31 departures.** Across three consecutive periods the ant leaves (204, 965) 31 times. The resulting turn sequence is enough to identify exactly two compatible L-first spellings through length 16. [Inspect each departure](https://lcww1.github.io/turmite-highway-atlas/shapes/4a56aecca7370c94036b.html#departures)

**Proof.** Starting from blank, the verifier checks propagation at move 2,734,109,696, works back to the last failed comparisons and checks propagation again at the first full event. [Physical trace](../../data/traces/LLLLRRLRLLLLRRLR.csv) · [Certificate](../../data/period-922/certificate.json) · [Reproduction](../../METHODS.md#period-922)

[Open the illustrated record](https://lcww1.github.io/turmite-highway-atlas/#LLLLRRLRLLLLRRLR) · [Check coverage for this word](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLLLRRLRLLLLRRLR)

<!-- claim-evidence -->
## Check the evidence

Find `LLLLRRLRLLLLRRLR/highway`, `LLLLRRLRLLLLRRLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLLRRLRLLLLRRLR` in the evidence tables.

`python3 tools/evidence.py LLLLRRLRLLLLRRLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLLRRLRLLLLRRLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLLRRLRLLLLRRLR 922 -1 5 2734106018
```
<!-- /claim-evidence -->
