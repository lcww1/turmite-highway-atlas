# LLLLLRLLLLLLRL

![Twelve repeats of the period-340 highway and one enlarged period](../../images/LLLLLRLLLLLLRL.png)

| From the blank start | Physical moves |
|---|---:|
| First periodic position | 2,380,778,934 |
| First periodic position and incoming heading | 2,380,778,935 |
| First periodic position, heading and read/write event | 2,380,779,272 |
| Least period | 340 |

Every 340 moves the head advances two cells east and two north. This plate starts at (210, 998), facing north, reading state 6.

**Rule determination. Repetition of a reported rule.** This is two copies of LLLLLRL. Tim McNamara reported its mirror RRRRRLR at period 340. Repetition preserves the turns. The fourteen-state reads become periodic 16 moves later than the seven-state reads. [Earlier board recheck](https://github.com/timClicks/turmite-autoresearch/blob/a9dfa4db41fd804621538207b652c955bd8db982/experiments/archive/2026-10-late-highway-board-check/results/recheck/RRRRRLR.csv#L2)

**Drawing and traversal.** In v1.6.0 this became the fifth traversal of the 20-edge drawing. The first four took 78, 372, 384 and 452 moves. We found the period in the earlier report and no matching ordered turn cycle in the sources checked. [Compare the two colour onsets](https://lcww1.github.io/turmite-highway-atlas/shapes/91bc7006e78512e53b53.html#period-340) · [Numbered records checked](../../data/period-340/volunteer-records.csv)

**Two clocks on the same route.** The [other spelling](../07/LLLLLRL.md) follows exactly the same path. A cell read as 7 in the longer rule becomes 0 in the shorter one. This hides the last difference between visits 340 moves apart, so each plate starts at its own first repeating full event.

**Proof.** A blank replay checks the translated forward rays, the last failed comparisons and the least period. [Physical trace](../../data/traces/LLLLLRLLLLLLRL.csv) · [Certificate and independent checks](../../data/period-340/certificate.json) · [Reproduction](../../METHODS.md#the-period-340-highway)

[Open the illustrated record](https://lcww1.github.io/turmite-highway-atlas/#LLLLLRLLLLLLRL) · [Check coverage for this word](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLLLLRLLLLLLRL)

<!-- claim-evidence -->
## Check the evidence

Find `LLLLLRLLLLLLRL/highway`, `LLLLLRLLLLLLRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLLLRLLLLLLRL` in the evidence tables.

`python3 tools/evidence.py LLLLLRLLLLLLRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLLLRLLLLLLRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLLLRLLLLLLRL 340 2 2 2380779272
```
<!-- /claim-evidence -->
