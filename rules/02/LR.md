# LR

![Head path of LR over twelve periods and an enlargement of one period](../../images/LR.png)

| From the blank start | Physical moves |
|---|---:|
| First periodic position | 9,976 |
| First periodic position and incoming heading | 9,977 |
| First periodic position, heading and read/write event | 9,977 |
| Least period | 104 |

Every 104 moves the ant advances **(+2, -2)** in (east, north) coordinates. The orange path is one period. Open and filled circles mark the start and finish of each panel.

**Rule determination. Previously reported.** The volunteer rule map assigns this literal start (or its whole-word mirror) to highway 2 by June 2023. [Langton’s Ant Project · rule 2, highway 2](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=2&fields=895) · [Gajardo, Lutfalla & Rao · classical highway](https://arxiv.org/abs/2409.10124)

**Drawing.** Earlier rule report. **Ordered traversal.** Earlier rule report. The cited report identifies the same deterministic blank start or a proved opening that fixes its path. This row credits that report for the highway.

**Proof.** Classical reference. The first full event above passes the forward-ray check from a blank replay. [Proof records](../../data/proof-records.json) · [Verification method](../../METHODS.md) · [Every departure of one period](../../data/traces/LR.csv)

[Open this rule in the atlas](https://lcww1.github.io/turmite-highway-atlas/#LR) · [Browse the catalogue](../../catalogue/)

<!-- claim-evidence -->
## Check the evidence

Find `LR/highway`, `LR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LR` in the evidence tables.

`python3 tools/evidence.py LR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LR 104 2 -2 9977
```
<!-- /claim-evidence -->
