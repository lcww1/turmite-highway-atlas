# LLRRRLRRLLRLLRR

![Head path of LLRRRLRRLLRLLRR over twelve periods and an enlargement of one period](../../images/LLRRRLRRLLRLLRR.png)

| From the blank start | Physical moves |
|---|---:|
| First periodic position | 171,500,358 |
| First periodic position and incoming heading | 171,500,359 |
| First periodic position, heading and read/write event | 171,500,359 |
| Least period | 1,196 |

Every 1,196 moves the ant advances **(+8, +8)** in (east, north) coordinates. The orange path is one period. Open and filled circles mark the start and finish of each panel.

**Rule determination. Apparently novel.** No earlier blank-start highway determination for this literal word or its mirror was located in the sources reviewed. [Volunteer rule 25,820 · ID 0](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=25820&fields=895)

**Drawing.** Earlier footprint. **Ordered traversal.** Earlier traversal. Langton’s Ant Project recorded rule 309,224,668 on 2024-11-20. Its certified replay follows the same 1,196 turns per period, allowing a change of starting step and a mirror. [Earlier numbered rule](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=309224668&fields=895) [Shape comparison and scope](../../SHAPES.md)

**Proof.** Survey certificate. The first full event above passes the forward-ray check from a blank replay. [Proof records](../../data/proof-records.json) · [Verification method](../../METHODS.md) · [Every departure of one period](../../data/traces/LLRRRLRRLLRLLRR.csv)

[Open this rule in the atlas](https://lcww1.github.io/turmite-highway-atlas/#LLRRRLRRLLRLLRR) · [Browse the catalogue](../../catalogue/)

<!-- claim-evidence -->
## Check the evidence

Find `LLRRRLRRLLRLLRR/highway`, `LLRRRLRRLLRLLRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRRRLRRLLRLLRR` in the evidence tables.

`python3 tools/evidence.py LLRRRLRRLLRLLRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRRRLRRLLRLLRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRRRLRRLLRLLRR 1196 8 8 171500359
```
<!-- /claim-evidence -->
