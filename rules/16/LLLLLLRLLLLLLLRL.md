# LLLLLLRLLLLLLLRL

![Twelve repeats of the period-396 highway and one enlarged period](../../images/LLLLLLRL.png)

| From the blank start | Physical moves |
|---|---:|
| First periodic position | 5,731,780,243 |
| First periodic position and incoming heading | 5,731,780,244 |
| First periodic position, heading and read/write event | 5,731,780,413 |
| Least period | 396 |

Every 396 moves the head advances two cells west and two south. The first full event occurs at (-1,007, 910), facing west, reading 15.

**Rule determination. Repetition of a reported rule.** This repeats LLLLLLRL twice. Tim McNamara reported the mirror of the eight-letter rule. Repetition preserves the path and turns. [McNamara · recheck for RRRRRRLR](https://github.com/timClicks/turmite-autoresearch/blob/a9dfa4db41fd804621538207b652c955bd8db982/experiments/archive/2026-10-late-highway-board-check/results/recheck/RRRRRRLR.csv#L2) · [Field Atlas · eight-letter proof](https://github.com/lcww1/turmite-field-atlas/blob/418d722c3c4c8c0fc264b9e171241bf27ced81c0/data/short-sweep/highways.csv#L44)

**Drawing and traversal. Earlier footprint. Earlier traversal.** The same 20-edge drawing appears in MrCamoga’s rule 11, recorded in 2019. The Field Atlas published the identical 396-turn cycle for the eight-letter word. Its doubled spelling changes the physical read at 160 phases. [Geometry source](https://github.com/lcww1/turmite-field-atlas/blob/418d722c3c4c8c0fc264b9e171241bf27ced81c0/data/short-sweep/periods.csv#L10116-L10511) · [Compare all ten lengths](https://lcww1.github.io/turmite-highway-atlas/shapes/91bc7006e78512e53b53.html#single-right)

**A period in detail.** The 8-letter turn word produces 42 right turns per period. Group consecutive left turns into complete four-move squares within each cyclic run. Here 82 squares account for 328 moves. The remaining 68 turns match the other nine lengths up to starting phase.

**Proof.** The blank replay tests propagation at move 5,731,781,431, reverses to the last failed comparisons and certifies the first full event. [Physical trace](../../data/traces/LLLLLLRLLLLLLLRL.csv) · [Certificate](../../data/single-right/certificate.json) · [Methods](../../METHODS.md#one-right-turn-in-the-rule) · [Review scope](../../SOURCES.md#one-right-turn-in-the-rule)

[Open the illustrated record](https://lcww1.github.io/turmite-highway-atlas/#LLLLLLRLLLLLLLRL) · [Check coverage for this word](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLLLLLRLLLLLLLRL)

<!-- claim-evidence -->
## Check the evidence

Find `LLLLLLRLLLLLLLRL/highway`, `LLLLLLRLLLLLLLRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLLLLRLLLLLLLRL` in the evidence tables.

`python3 tools/evidence.py LLLLLLRLLLLLLLRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLLLLRLLLLLLLRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLLLLRLLLLLLLRL 396 -2 -2 5731780413
```
<!-- /claim-evidence -->
