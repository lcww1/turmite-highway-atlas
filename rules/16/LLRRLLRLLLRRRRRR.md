# LLRRLLRLLLRRRRRR

![Head path of LLRRLLRLLLRRRRRR over twelve periods and an enlargement of one period](../../images/LLRRLLRLLLRRRRRR.png)

| From the blank start | Physical moves |
|---|---:|
| First periodic position | 2,888,787 |
| First periodic position and incoming heading | 2,888,788 |
| First periodic position, heading and read/write event | 2,888,788 |
| Least period | 536 |

Every 536 moves the ant advances **(+4, -4)** in (east, north) coordinates. The orange path is one period. Open and filled circles mark the start and finish of each panel.

**Rule determination. Apparently novel.** No earlier blank-start highway determination for this literal word or its mirror was located in the sources reviewed. [Volunteer rule 64,588 · ID 0](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=64588&fields=895)

**Drawing.** Earlier footprint. **Ordered traversal.** Earlier traversal. Langton’s Ant Project recorded rule 196,281,267 on 2023-06-06. Its certified replay follows the same 536 turns per period, allowing a change of starting step and a mirror. [Earlier numbered rule](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=196281267&fields=895) [Shape comparison and scope](../../SHAPES.md)

**Proof.** Survey certificate. The first full event above passes the forward-ray check from a blank replay. [Proof records](../../data/proof-records.json) · [Verification method](../../METHODS.md) · [Every departure of one period](../../data/traces/LLRRLLRLLLRRRRRR.csv)

[Open this rule in the atlas](https://lcww1.github.io/turmite-highway-atlas/#LLRRLLRLLLRRRRRR) · [Browse the catalogue](../../catalogue/)

<!-- claim-evidence -->
## Check the evidence

Find `LLRRLLRLLLRRRRRR/highway`, `LLRRLLRLLLRRRRRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRRLLRLLLRRRRRR` in the evidence tables.

`python3 tools/evidence.py LLRRLLRLLLRRRRRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRRLLRLLLRRRRRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRRLLRLLLRRRRRR 536 4 -4 2888788
```
<!-- /claim-evidence -->
