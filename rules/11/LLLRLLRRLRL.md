# LLLRLLRRLRL

![Head path of LLLRLLRRLRL over twelve periods and an enlargement of one period](../../images/LLLRLLRRLRL.png)

| From the blank start | Physical moves |
|---|---:|
| First periodic position | 137,412,688 |
| First periodic position and incoming heading | 137,412,689 |
| First periodic position, heading and read/write event | 137,412,690 |
| Least period | 1,068 |

Every 1,068 moves the ant advances **(+6, +6)** in (east, north) coordinates. The orange path is one period. Open and filled circles mark the start and finish of each panel.

**Rule determination. Previously reported.** The volunteer rule map assigns this literal start (or its whole-word mirror) to highway 163 by June 2023. [Langton’s Ant Project · rule 1,335, highway 163](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=1335&fields=895)

**Drawing.** Earlier rule report. **Ordered traversal.** Earlier rule report. The cited report identifies the same deterministic blank start or a proved opening that fixes its path. This row credits that report for the highway.

**Proof.** Survey certificate. The first full event above passes the forward-ray check from a blank replay. [Proof records](../../data/proof-records.json) · [Verification method](../../METHODS.md) · [Every departure of one period](../../data/traces/LLLRLLRRLRL.csv)

[Open this rule in the atlas](https://lcww1.github.io/turmite-highway-atlas/#LLLRLLRRLRL) · [Browse the catalogue](../../catalogue/)

<!-- claim-evidence -->
## Check the evidence

Find `LLLRLLRRLRL/highway`, `LLLRLLRRLRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLRLLRRLRL` in the evidence tables.

`python3 tools/evidence.py LLLRLLRRLRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLRLLRRLRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLRLLRRLRL 1068 6 6 137412690
```
<!-- /claim-evidence -->
