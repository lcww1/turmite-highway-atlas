# LLLLLLLLLLLLLLRL

![Twelve repeats of the period-844 highway and one enlarged period](../../images/LLLLLLLLLLLLLLRL.png)

| From the blank start | Physical moves |
|---|---:|
| First periodic position | 10,187,948,616 |
| First periodic position and incoming heading | 10,187,948,617 |
| First periodic position, heading and read/write event | 10,187,948,653 |
| Least period | 844 |

Every 844 moves the head advances two cells east and two north. The first full event occurs at (171, 1,296), facing east, reading 9.

**Rule determination. Apparently novel.** The dated rule maps and the live entry for 49,151 show no highway assignment. No earlier determination for this blank start or its mirror was found in the sources reviewed on 12 December 2026. [Langton’s Ant Project · rule 49,151, ID 0](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=49151&fields=1023)

**Drawing and traversal. Earlier footprint. Apparently new traversal.** The same 20-edge drawing appears in MrCamoga’s rule 11, recorded in 2019. No matching 844-turn cycle was found in the reviewed sources. The other nine lengths in the comparison follow different orders. [Geometry source](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=11&fields=1023) · [Compare all ten lengths](https://lcww1.github.io/turmite-highway-atlas/shapes/91bc7006e78512e53b53.html#single-right)

**A period in detail.** The 16-letter turn word produces 42 right turns per period. Group consecutive left turns into complete four-move squares within each cyclic run. Here 194 squares account for 776 moves. The remaining 68 turns match the other nine lengths up to starting phase.

**Proof.** The blank replay tests propagation at move 10,188,000,000, reverses to the last failed comparisons and certifies the first full event. [Physical trace](../../data/traces/LLLLLLLLLLLLLLRL.csv) · [Certificate](../../data/single-right/certificate.json) · [Methods](../../METHODS.md#one-right-turn-in-the-rule) · [Review scope](../../SOURCES.md#one-right-turn-in-the-rule)

[Open the illustrated record](https://lcww1.github.io/turmite-highway-atlas/#LLLLLLLLLLLLLLRL) · [Check coverage for this word](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLLLLLLLLLLLLLRL)

<!-- claim-evidence -->
## Check the evidence

Find `LLLLLLLLLLLLLLRL/highway`, `LLLLLLLLLLLLLLRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLLLLLLLLLLLLRL` in the evidence tables.

`python3 tools/evidence.py LLLLLLLLLLLLLLRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLLLLLLLLLLLLRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLLLLLLLLLLLLRL 844 2 2 10187948653
```
<!-- /claim-evidence -->
