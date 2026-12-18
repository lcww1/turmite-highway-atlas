# LLLLLRLRRLLRR

![Head path of LLLLLRLRRLLRR over twelve periods and an enlargement of one period](../../images/LLLLLRLRRLLRR.png)

| From the blank start | Physical moves |
|---|---:|
| First periodic position | 468,006,390 |
| First periodic position and incoming heading | 468,006,391 |
| First periodic position, heading and read/write event | 468,006,404 |
| Least period | 324 |

Every 324 moves the ant advances **(-2, +2)** in (east, north) coordinates. The orange path is one period. Open and filled circles mark the start and finish of each panel.

**Rule determination. Apparently novel.** No earlier blank-start highway determination for this literal word or its mirror was located in the sources reviewed. [Volunteer rule 6,560 · ID 0](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=6560&fields=895)

**Drawing.** Earlier footprint. **Ordered traversal.** Apparently new traversal. Langton’s Ant Project recorded rule 15,688,224 on 2020-11-14. Its 324-move highway covers exactly the same lattice edges. The 324-move traversal here has a different turn order. No earlier match for its ordered turns was found in the reviewed sources. [Earlier numbered rule](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=15688224&fields=895) [Shape comparison and scope](../../SHAPES.md)

**Proof.** Survey certificate. The first full event above passes the forward-ray check from a blank replay. [Proof records](../../data/proof-records.json) · [Verification method](../../METHODS.md) · [Every departure of one period](../../data/traces/LLLLLRLRRLLRR.csv)

[Open this rule in the atlas](https://lcww1.github.io/turmite-highway-atlas/#LLLLLRLRRLLRR) · [Browse the catalogue](../../catalogue/)

<!-- claim-evidence -->
## Check the evidence

Find `LLLLLRLRRLLRR/highway`, `LLLLLRLRRLLRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLLLRLRRLLRR` in the evidence tables.

`python3 tools/evidence.py LLLLLRLRRLLRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLLLRLRRLLRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLLLRLRRLLRR 324 -2 2 468006404
```
<!-- /claim-evidence -->
