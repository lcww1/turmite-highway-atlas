# LLRRLRLLLLRRLLRR

![Head path of LLRRLRLLLLRRLLRR over twelve periods and an enlargement of one period](../../images/LLRRLRLLLLRRLLRR.png)

| From the blank start | Physical moves |
|---|---:|
| First periodic position | 9,408,717 |
| First periodic position and incoming heading | 9,408,718 |
| First periodic position, heading and read/write event | 9,408,719 |
| Least period | 108 |

Every 108 moves the ant advances **(-2, +2)** in (east, north) coordinates. The orange path is one period. Open and filled circles mark the start and finish of each panel.

**Rule determination. Previously reported.** The volunteer rule map assigns this literal start (or its whole-word mirror) to highway 267 by June 2023. [Langton’s Ant Project · rule 52,268, highway 267](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=52268&fields=895)

**Drawing.** Earlier rule report. **Ordered traversal.** Earlier rule report. The cited report identifies the same deterministic blank start or a proved opening that fixes its path. This row credits that report for the highway.

**Proof.** Survey certificate. The first full event above passes the forward-ray check from a blank replay. [Proof records](../../data/proof-records.json) · [Verification method](../../METHODS.md) · [Every departure of one period](../../data/traces/LLRRLRLLLLRRLLRR.csv)

[Open this rule in the atlas](https://lcww1.github.io/turmite-highway-atlas/#LLRRLRLLLLRRLLRR) · [Browse the catalogue](../../catalogue/)

<!-- claim-evidence -->
## Check the evidence

Find `LLRRLRLLLLRRLLRR/highway`, `LLRRLRLLLLRRLLRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRRLRLLLLRRLLRR` in the evidence tables.

`python3 tools/evidence.py LLRRLRLLLLRRLLRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRRLRLLLLRRLLRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRRLRLLLLRRLLRR 108 -2 2 9408719
```
<!-- /claim-evidence -->
