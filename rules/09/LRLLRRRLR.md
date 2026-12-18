# LRLLRRRLR

![Head path of LRLLRRRLR over twelve periods and an enlargement of one period](../../images/LRLLRRRLR.png)

| From the blank start | Physical moves |
|---|---:|
| First periodic position | 108,307,758 |
| First periodic position and incoming heading | 108,307,759 |
| First periodic position, heading and read/write event | 108,307,998 |
| Least period | 520 |

Every 520 moves the ant advances **(-4, -4)** in (east, north) coordinates. The orange path is one period. Open and filled circles mark the start and finish of each panel.

**Rule determination. Previously reported.** The volunteer rule map assigns this literal start (or its whole-word mirror) to highway 81 by June 2023. [Langton’s Ant Project · rule 370, highway 81](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=370&fields=895) · [McNamara · larger-board replay](https://github.com/timClicks/turmite-autoresearch/blob/a9dfa4db41fd804621538207b652c955bd8db982/experiments/active/2026-11-late-highway-1e8-board-check/results/recheck_65536/RLRRLLLRL.csv#L2)

**Drawing.** Earlier rule report. **Ordered traversal.** Earlier rule report. The cited report identifies the same deterministic blank start or a proved opening that fixes its path. This row credits that report for the highway.

**Proof.** Survey certificate. The first full event above passes the forward-ray check from a blank replay. [Proof records](../../data/proof-records.json) · [Verification method](../../METHODS.md) · [Every departure of one period](../../data/traces/LRLLRRRLR.csv)

[Open this rule in the atlas](https://lcww1.github.io/turmite-highway-atlas/#LRLLRRRLR) · [Browse the catalogue](../../catalogue/)

<!-- claim-evidence -->
## Check the evidence

Find `LRLLRRRLR/highway`, `LRLLRRRLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLLRRRLR` in the evidence tables.

`python3 tools/evidence.py LRLLRRRLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLLRRRLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLLRRRLR 520 -4 -4 108307998
```
<!-- /claim-evidence -->
