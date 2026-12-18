# LLRLRRLRLLRRRLR

![Head path of LLRLRRLRLLRRRLR over twelve periods and an enlargement of one period](../../images/LLRLRRLRLLRRRLR.png)

| From the blank start | Physical moves |
|---|---:|
| First periodic position | 491,135,440 |
| First periodic position and incoming heading | 491,135,441 |
| First periodic position, heading and read/write event | 491,135,441 |
| Least period | 936 |

Every 936 moves the ant advances **(-6, -6)** in (east, north) coordinates. The orange path is one period. Open and filled circles mark the start and finish of each panel.

**Rule determination. Apparently novel.** No earlier blank-start highway determination for this literal word or its mirror was located in the sources reviewed. [Volunteer rule 23,732 · ID 0](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=23732&fields=895)

**Drawing.** Earlier footprint. **Ordered traversal.** Earlier traversal. Langton’s Ant Project recorded rule 1,394,507 on 2020-05-12. Its certified replay follows the same 936 turns per period, allowing a change of starting step and a mirror. [Earlier numbered rule](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=1394507&fields=895) [Shape comparison and scope](../../SHAPES.md)

**Proof.** Survey certificate. The first full event above passes the forward-ray check from a blank replay. [Proof records](../../data/proof-records.json) · [Verification method](../../METHODS.md) · [Every departure of one period](../../data/traces/LLRLRRLRLLRRRLR.csv)

[Open this rule in the atlas](https://lcww1.github.io/turmite-highway-atlas/#LLRLRRLRLLRRRLR) · [Browse the catalogue](../../catalogue/)

<!-- claim-evidence -->
## Check the evidence

Find `LLRLRRLRLLRRRLR/highway`, `LLRLRRLRLLRRRLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRLRRLRLLRRRLR` in the evidence tables.

`python3 tools/evidence.py LLRLRRLRLLRRRLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRLRRLRLLRRRLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRLRRLRLLRRRLR 936 -6 -6 491135441
```
<!-- /claim-evidence -->
