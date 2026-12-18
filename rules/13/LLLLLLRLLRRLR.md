# LLLLLLRLLRRLR

![Head path of LLLLLLRLLRRLR over twelve periods and an enlargement of one period](../../images/LLLLLLRLLRRLR.png)

| From the blank start | Physical moves |
|---|---:|
| First periodic position | 99,008,355 |
| First periodic position and incoming heading | 99,008,356 |
| First periodic position, heading and read/write event | 99,009,716 |
| Least period | 340 |

Every 340 moves the ant advances **(+2, +2)** in (east, north) coordinates. The orange path is one period. Open and filled circles mark the start and finish of each panel.

**Rule determination. Previously reported.** The volunteer rule map assigns this literal start (or its whole-word mirror) to highway 475 by June 2023. [Langton’s Ant Project · rule 5,696, highway 475](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=5696&fields=895)

**Drawing.** Earlier rule report. **Ordered traversal.** Earlier rule report. The cited report identifies the same deterministic blank start or a proved opening that fixes its path. This row credits that report for the highway.

**Proof.** Survey certificate. The first full event above passes the forward-ray check from a blank replay. [Proof records](../../data/proof-records.json) · [Verification method](../../METHODS.md) · [Every departure of one period](../../data/traces/LLLLLLRLLRRLR.csv)

[Open this rule in the atlas](https://lcww1.github.io/turmite-highway-atlas/#LLLLLLRLLRRLR) · [Browse the catalogue](../../catalogue/)

<!-- claim-evidence -->
## Check the evidence

Find `LLLLLLRLLRRLR/highway`, `LLLLLLRLLRRLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLLLLRLLRRLR` in the evidence tables.

`python3 tools/evidence.py LLLLLLRLLRRLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLLLLRLLRRLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLLLLRLLRRLR 340 2 2 99009716
```
<!-- /claim-evidence -->
