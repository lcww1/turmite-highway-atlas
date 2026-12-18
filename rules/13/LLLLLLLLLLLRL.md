# LLLLLLLLLLLRL

![Twelve repeats of the period-676 highway and one enlarged period](../../images/LLLLLLLLLLLRL.png)

| From the blank start | Physical moves |
|---|---:|
| First periodic position | 245,094 |
| First periodic position and incoming heading | 245,095 |
| First periodic position, heading and read/write event | 245,516 |
| Least period | 676 |

Every 676 moves the head advances two cells east and two south. The first full event occurs at (22, -42), facing south, reading 12.

**Rule determination. Previously reported.** MrCamoga recorded numbered rule 6,143 on 23 April 2019. All three dated maps agree. A fresh replay of the mirror recovers the same turn sequence. [Langton’s Ant Project · rule 6,143, highway 447](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=6143&fields=1023)

**Drawing and traversal. Earlier footprint. Earlier traversal.** The same 20-edge drawing appears in MrCamoga’s rule 11, recorded in 2019. The numbered record for 6,143 also reproduces the exact 676-turn order up to reflection and phase. [Geometry source](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=6143&fields=1023) · [Compare all ten lengths](https://lcww1.github.io/turmite-highway-atlas/shapes/91bc7006e78512e53b53.html#single-right)

**A period in detail.** The 13-letter turn word produces 42 right turns per period. Group consecutive left turns into complete four-move squares within each cyclic run. Here 152 squares account for 608 moves. The remaining 68 turns match the other nine lengths up to starting phase.

**Proof.** The blank replay tests propagation at move 346,788, reverses to the last failed comparisons and certifies the first full event. [Physical trace](../../data/traces/LLLLLLLLLLLRL.csv) · [Certificate](../../data/single-right/certificate.json) · [Methods](../../METHODS.md#one-right-turn-in-the-rule) · [Review scope](../../SOURCES.md#one-right-turn-in-the-rule)

[Open the illustrated record](https://lcww1.github.io/turmite-highway-atlas/#LLLLLLLLLLLRL) · [Check coverage for this word](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLLLLLLLLLLRL)

<!-- claim-evidence -->
## Check the evidence

Find `LLLLLLLLLLLRL/highway`, `LLLLLLLLLLLRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLLLLLLLLLRL` in the evidence tables.

`python3 tools/evidence.py LLLLLLLLLLLRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLLLLLLLLLRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLLLLLLLLLRL 676 2 -2 245516
```
<!-- /claim-evidence -->
