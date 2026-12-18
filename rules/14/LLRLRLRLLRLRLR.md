# LLRLRLRLLRLRLR

![Twelve periods of the period-196 highway and one enlarged period](../../images/LLRLRLR.png)

| From the blank start | Physical moves |
|---|---:|
| First periodic position | 1,880,688,044 |
| First periodic position and incoming heading | 1,880,688,045 |
| First periodic position, heading and read/write event | 1,880,688,045 |
| Least period | 196 |

Every 196 moves the ant travels two cells east and two south. The plate starts at (923, −248), facing east and reading 5.

**Rule determination. Repetition of a reported rule.** This is two copies of LLRLRLR. Tim McNamara reported the mirror of the shorter rule. Repetition preserves the entire path, and the blank replay confirms the same three onsets. [McNamara · board recheck for RRLRLRL](https://github.com/timClicks/turmite-autoresearch/blob/a9dfa4db41fd804621538207b652c955bd8db982/experiments/archive/2026-10-late-highway-board-check/results/recheck/RRLRLRL.csv#L2)

**Drawing and traversal. Both previously recorded.** MrCamoga’s 2020 rules 316,843 and 469,588 follow this exact 196-turn cycle up to phase and reflection. The same 40-edge drawing also has 324- and 880-move traversals. [Compare ten traversals of the drawing](https://lcww1.github.io/turmite-highway-atlas/shapes/994738c87b383fce94ca.html#comparison)

The seven- and fourteen-letter walks agree in position and heading at every move. They have the same plate and separate traces. Their physical reads differ at 62 of the 196 phases. Reducing the longer counter modulo seven recovers every short read. [Earlier rule 316,843](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=316843&fields=1023) · [Earlier rule 469,588](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=469588&fields=1023)

**Proof.** The blank replay checks propagation at move 1,880,688,632, reverses to the last failed comparisons and certifies the first full event. [Physical trace](../../data/traces/LLRLRLRLLRLRLR.csv) · [Certificate](../../data/period-196/certificate.json) · [Reproduction](../../METHODS.md#the-40-edge-drawing)

[Open the illustrated record](https://lcww1.github.io/turmite-highway-atlas/#LLRLRLRLLRLRLR) · [Check coverage for this word](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLRLRLRLLRLRLR)

<!-- claim-evidence -->
## Check the evidence

Find `LLRLRLRLLRLRLR/highway`, `LLRLRLRLLRLRLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRLRLRLLRLRLR` in the evidence tables.

`python3 tools/evidence.py LLRLRLRLLRLRLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRLRLRLLRLRLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRLRLRLLRLRLR 196 2 -2 1880688045
```
<!-- /claim-evidence -->
