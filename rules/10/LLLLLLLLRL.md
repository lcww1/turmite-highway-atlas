# LLLLLLLLRL

![Twelve repeats of the period-508 highway and one enlarged period](../../images/LLLLLLLLRL.png)

| From the blank start | Physical moves |
|---|---:|
| First periodic position | 2,129,849,669 |
| First periodic position and incoming heading | 2,129,849,670 |
| First periodic position, heading and read/write event | 2,129,849,732 |
| Least period | 508 |

Every 508 moves the head advances two cells west and two north. The first full event occurs at (-818, 104), facing north, reading 9.

**Rule determination. Previously reported.** Tim McNamara reported period 508 and the same path onset for the mirror RRRRRRRRLR. [McNamara · recheck for RRRRRRRRLR](https://github.com/timClicks/turmite-autoresearch/blob/a9dfa4db41fd804621538207b652c955bd8db982/experiments/archive/2026-10-late-highway-board-check/results/recheck/RRRRRRRRLR.csv#L2)

**Drawing and traversal. Earlier footprint. First archived here in reviewed sources.** The same 20-edge drawing appears in MrCamoga’s rule 11, recorded in 2019. The board report gives the period and drift. No earlier matching 508-turn sequence was found among the checked records. [Geometry source](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=11&fields=1023) · [Compare all ten lengths](https://lcww1.github.io/turmite-highway-atlas/shapes/91bc7006e78512e53b53.html#single-right)

**A period in detail.** The 10-letter turn word produces 42 right turns per period. Group consecutive left turns into complete four-move squares within each cyclic run. Here 110 squares account for 440 moves. The remaining 68 turns match the other nine lengths up to starting phase.

**Proof.** The blank replay tests propagation at move 2,129,851,193, reverses to the last failed comparisons and certifies the first full event. [Physical trace](../../data/traces/LLLLLLLLRL.csv) · [Certificate](../../data/single-right/certificate.json) · [Methods](../../METHODS.md#one-right-turn-in-the-rule) · [Review scope](../../SOURCES.md#one-right-turn-in-the-rule)

[Open the illustrated record](https://lcww1.github.io/turmite-highway-atlas/#LLLLLLLLRL) · [Check coverage for this word](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLLLLLLLRL)

<!-- claim-evidence -->
## Check the evidence

Find `LLLLLLLLRL/highway`, `LLLLLLLLRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLLLLLLRL` in the evidence tables.

`python3 tools/evidence.py LLLLLLLLRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLLLLLLRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLLLLLLRL 508 -2 2 2129849732
```
<!-- /claim-evidence -->
