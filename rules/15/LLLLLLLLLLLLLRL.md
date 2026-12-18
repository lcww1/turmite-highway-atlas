# LLLLLLLLLLLLLRL

![Twelve repeats of the period-788 highway and one enlarged period](../../images/LLLLLLLLLLLLLRL.png)

| From the blank start | Physical moves |
|---|---:|
| First periodic position | 841,401,084 |
| First periodic position and incoming heading | 841,401,085 |
| First periodic position, heading and read/write event | 841,401,379 |
| Least period | 788 |

Every 788 moves the head advances two cells east and two north. The first full event occurs at (472, 381), facing east, reading 8.

**Rule determination. Apparently novel.** The dated rule maps and the live entry for 24,575 show no highway assignment. No earlier determination for this blank start or its mirror was found in the sources reviewed on 12 December 2026. [Langton’s Ant Project · rule 24,575, ID 0](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=24575&fields=1023)

**Drawing and traversal. Earlier footprint. Apparently new traversal.** The same 20-edge drawing appears in MrCamoga’s rule 11, recorded in 2019. No matching 788-turn cycle was found in the reviewed sources. The other nine lengths in the comparison follow different orders. [Geometry source](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=11&fields=1023) · [Compare all ten lengths](https://lcww1.github.io/turmite-highway-atlas/shapes/91bc7006e78512e53b53.html#single-right)

**A period in detail.** The 15-letter turn word produces 42 right turns per period. Group consecutive left turns into complete four-move squares within each cyclic run. Here 180 squares account for 720 moves. The remaining 68 turns match the other nine lengths up to starting phase.

**Proof.** The blank replay tests propagation at move 842,000,000, reverses to the last failed comparisons and certifies the first full event. [Physical trace](../../data/traces/LLLLLLLLLLLLLRL.csv) · [Certificate](../../data/single-right/certificate.json) · [Methods](../../METHODS.md#one-right-turn-in-the-rule) · [Review scope](../../SOURCES.md#one-right-turn-in-the-rule)

[Open the illustrated record](https://lcww1.github.io/turmite-highway-atlas/#LLLLLLLLLLLLLRL) · [Check coverage for this word](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLLLLLLLLLLLLRL)

<!-- claim-evidence -->
## Check the evidence

Find `LLLLLLLLLLLLLRL/highway`, `LLLLLLLLLLLLLRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLLLLLLLLLLLRL` in the evidence tables.

`python3 tools/evidence.py LLLLLLLLLLLLLRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLLLLLLLLLLLRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLLLLLLLLLLLRL 788 2 2 841401379
```
<!-- /claim-evidence -->
