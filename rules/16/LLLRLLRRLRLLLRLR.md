# LLLRLLRRLRLLLRLR

![Head path of LLLRLLRRLRLLLRLR over twelve periods and an enlargement of one period](../../images/LLLRLLRRLRLLLRLR.png)

| From the blank start | Physical moves |
|---|---:|
| First periodic position | 827,033,189 |
| First periodic position and incoming heading | 827,033,190 |
| First periodic position, heading and read/write event | 827,033,190 |
| Least period | 1,440 |

Every 1,440 moves the ant advances **(+6, +6)** in (east, north) coordinates. The orange path is one period. Open and filled circles mark the start and finish of each panel.

**Rule determination. Apparently novel.** No earlier blank-start highway determination for this literal word or its mirror was located in the sources reviewed. [Volunteer rule 41,672 · ID 0](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=41672&fields=895)

**Drawing.** Earlier footprint. **Ordered traversal.** Apparently new traversal. Langton’s Ant Project recorded rule 1,596,727 on 2020-02-20. Its 1,440-move highway covers exactly the same lattice edges. The 1,440-move traversal here has a different turn order. No earlier match for its ordered turns was found in the reviewed sources. [Earlier numbered rule](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=1596727&fields=895) [Shape comparison and scope](../../SHAPES.md)

**Proof.** Survey certificate. The first full event above passes the forward-ray check from a blank replay. [Proof records](../../data/proof-records.json) · [Verification method](../../METHODS.md) · [Every departure of one period](../../data/traces/LLLRLLRRLRLLLRLR.csv)

[Open this rule in the atlas](https://lcww1.github.io/turmite-highway-atlas/#LLLRLLRRLRLLLRLR) · [Browse the catalogue](../../catalogue/)

<!-- claim-evidence -->
## Check the evidence

Find `LLLRLLRRLRLLLRLR/highway`, `LLLRLLRRLRLLLRLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLRLLRRLRLLLRLR` in the evidence tables.

`python3 tools/evidence.py LLLRLLRRLRLLLRLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLRLLRRLRLLLRLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLRLLRRLRLLLRLR 1440 6 6 827033190
```
<!-- /claim-evidence -->
