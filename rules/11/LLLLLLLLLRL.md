# LLLLLLLLLRL

![Twelve repeats of the period-564 highway and one enlarged period](../../images/LLLLLLLLLRL.png)

| From the blank start | Physical moves |
|---|---:|
| First periodic position | 51,904,606 |
| First periodic position and incoming heading | 51,904,607 |
| First periodic position, heading and read/write event | 51,904,897 |
| Least period | 564 |

Every 564 moves the head advances two cells west and two south. The first full event occurs at (-109, -188), facing west, reading 4.

**Rule determination. Previously reported.** MrCamoga recorded numbered rule 1,535 on 23 April 2019. All three dated maps agree. A fresh replay of the mirror recovers the same turn sequence. [Langton’s Ant Project · rule 1,535, highway 169](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=1535&fields=1023) · [McNamara · rectangle certificate](https://github.com/timClicks/turmite-autoresearch/blob/a9dfa4db41fd804621538207b652c955bd8db982/experiments/archive/2026-10-highway-decider/results/decide_all.csv#L1497)

**Drawing and traversal. Earlier footprint. Earlier traversal.** The same 20-edge drawing appears in MrCamoga’s rule 11, recorded in 2019. The numbered record for 1,535 also reproduces the exact 564-turn order up to reflection and phase. [Geometry source](https://github.com/timClicks/turmite-autoresearch/blob/a9dfa4db41fd804621538207b652c955bd8db982/experiments/archive/2026-10-highway-preconditions/results/seeds.tsv#L242) · [Compare all ten lengths](https://lcww1.github.io/turmite-highway-atlas/shapes/91bc7006e78512e53b53.html#single-right)

**A period in detail.** The 11-letter turn word produces 42 right turns per period. Group consecutive left turns into complete four-move squares within each cyclic run. Here 124 squares account for 496 moves. The remaining 68 turns match the other nine lengths up to starting phase.

**Proof.** The blank replay tests propagation at move 51,906,298, reverses to the last failed comparisons and certifies the first full event. [Physical trace](../../data/traces/LLLLLLLLLRL.csv) · [Certificate](../../data/single-right/certificate.json) · [Methods](../../METHODS.md#one-right-turn-in-the-rule) · [Review scope](../../SOURCES.md#one-right-turn-in-the-rule)

[Open the illustrated record](https://lcww1.github.io/turmite-highway-atlas/#LLLLLLLLLRL) · [Check coverage for this word](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLLLLLLLLRL)

<!-- claim-evidence -->
## Check the evidence

Find `LLLLLLLLLRL/highway`, `LLLLLLLLLRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLLLLLLLRL` in the evidence tables.

`python3 tools/evidence.py LLLLLLLLLRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLLLLLLLRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLLLLLLLRL 564 -2 -2 51904897
```
<!-- /claim-evidence -->
