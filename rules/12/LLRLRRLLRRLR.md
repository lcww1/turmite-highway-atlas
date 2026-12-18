# LLRLRRLLRRLR

![Head path of LLRLRRLLRRLR over twelve periods and an enlargement of one period](../../images/LLRLRRLLRRLR.png)

| From the blank start | Physical moves |
|---|---:|
| First periodic position | 96,822,179 |
| First periodic position and incoming heading | 96,822,180 |
| First periodic position, heading and read/write event | 96,822,182 |
| Least period | 152 |

Every 152 moves the ant advances **(+2, +2)** in (east, north) coordinates. The orange path is one period. Open and filled circles mark the start and finish of each panel.

**Rule determination. Previously reported.** The earlier record for the mirror RRLRLLRRLLRL gives period 152 and the corresponding signed displacement. [McNamara · rectangle certificate](https://github.com/timClicks/turmite-autoresearch/blob/a9dfa4db41fd804621538207b652c955bd8db982/experiments/archive/2026-10-highway-decider/results/decide_all.csv#L2187)

**Drawing.** Earlier rule report. **Ordered traversal.** Earlier rule report. The cited report identifies the same deterministic blank start or a proved opening that fixes its path. This row credits that report for the highway.

**Proof.** Survey certificate. The first full event above passes the forward-ray check from a blank replay. [Proof records](../../data/proof-records.json) · [Verification method](../../METHODS.md) · [Every departure of one period](../../data/traces/LLRLRRLLRRLR.csv)

[Open this rule in the atlas](https://lcww1.github.io/turmite-highway-atlas/#LLRLRRLLRRLR) · [Browse the catalogue](../../catalogue/)

<!-- claim-evidence -->
## Check the evidence

Find `LLRLRRLLRRLR/highway`, `LLRLRRLLRRLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRLRRLLRRLR` in the evidence tables.

`python3 tools/evidence.py LLRLRRLLRRLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRLRRLLRRLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRLRRLLRRLR 152 2 2 96822182
```
<!-- /claim-evidence -->
