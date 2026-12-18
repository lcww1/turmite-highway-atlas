# LLRRLRRRLRLLL

![Head path of LLRRLRRRLRLLL over twelve periods and an enlargement of one period](../../images/LLRRLRRRLRLLL.png)

| From the blank start | Physical moves |
|---|---:|
| First periodic position | 6,808,535 |
| First periodic position and incoming heading | 6,808,536 |
| First periodic position, heading and read/write event | 6,808,537 |
| Least period | 2,632 |

Every 2,632 moves the ant advances **(+0, -12)** in (east, north) coordinates. The orange path is one period. Open and filled circles mark the start and finish of each panel.

**Rule determination. Previously reported.** The volunteer rule map assigns this literal start (or its whole-word mirror) to highway 510 by June 2023. [Langton’s Ant Project · rule 7,443, highway 510](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=7443&fields=895)

**Drawing.** Earlier rule report. **Ordered traversal.** Earlier rule report. The cited report identifies the same deterministic blank start or a proved opening that fixes its path. This row credits that report for the highway.

**Proof.** Survey certificate. The first full event above passes the forward-ray check from a blank replay. [Proof records](../../data/proof-records.json) · [Verification method](../../METHODS.md) · [Every departure of one period](../../data/traces/LLRRLRRRLRLLL.csv)

[Open this rule in the atlas](https://lcww1.github.io/turmite-highway-atlas/#LLRRLRRRLRLLL) · [Browse the catalogue](../../catalogue/)

<!-- claim-evidence -->
## Check the evidence

Find `LLRRLRRRLRLLL/highway`, `LLRRLRRRLRLLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRRLRRRLRLLL` in the evidence tables.

`python3 tools/evidence.py LLRRLRRRLRLLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRRLRRRLRLLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRRLRRRLRLLL 2632 0 -12 6808537
```
<!-- /claim-evidence -->
