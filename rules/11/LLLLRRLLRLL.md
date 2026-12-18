# LLLLRRLLRLL

![Head path of LLLLRRLLRLL over twelve periods and an enlargement of one period](../../images/LLLLRRLLRLL.png)

| From the blank start | Physical moves |
|---|---:|
| First periodic position | 146 |
| First periodic position and incoming heading | 147 |
| First periodic position, heading and read/write event | 171 |
| Least period | 132 |

Every 132 moves the ant advances **(+2, +2)** in (east, north) coordinates. The orange path is one period. Open and filled circles mark the start and finish of each panel.

**Rule determination. Previously reported.** The volunteer rule map assigns this literal start (or its whole-word mirror) to highway 73 by June 2023. [Langton’s Ant Project · rule 1,743, highway 73](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=1743&fields=895) · [McNamara · rectangle certificate](https://github.com/timClicks/turmite-autoresearch/blob/a9dfa4db41fd804621538207b652c955bd8db982/experiments/archive/2026-10-highway-decider/results/decide_all.csv#L1593)

**Drawing.** Earlier rule report. **Ordered traversal.** Earlier rule report. The cited report identifies the same deterministic blank start or a proved opening that fixes its path. This row credits that report for the highway.

**Proof.** Survey certificate. The first full event above passes the forward-ray check from a blank replay. [Proof records](../../data/proof-records.json) · [Verification method](../../METHODS.md) · [Every departure of one period](../../data/traces/LLLLRRLLRLL.csv)

[Open this rule in the atlas](https://lcww1.github.io/turmite-highway-atlas/#LLLLRRLLRLL) · [Browse the catalogue](../../catalogue/)

<!-- claim-evidence -->
## Check the evidence

Find `LLLLRRLLRLL/highway`, `LLLLRRLLRLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLLRRLLRLL` in the evidence tables.

`python3 tools/evidence.py LLLLRRLLRLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLLRRLLRLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLLRRLLRLL 132 2 2 171
```
<!-- /claim-evidence -->
