# LLRRLRLRRLLR

![Head path of LLRRLRLRRLLR over twelve periods and an enlargement of one period](../../images/LLRRLRLRRLLR.png)

| From the blank start | Physical moves |
|---|---:|
| First periodic position | 54,888 |
| First periodic position and incoming heading | 54,889 |
| First periodic position, heading and read/write event | 54,889 |
| Least period | 46 |

Every 46 moves the ant advances **(-1, -1)** in (east, north) coordinates. The orange path is one period. Open and filled circles mark the start and finish of each panel.

**Rule determination. Previously reported.** The volunteer rule map assigns this literal start (or its whole-word mirror) to highway 50 by June 2023. [Langton’s Ant Project · rule 2,476, highway 50](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=2476&fields=895) · [McNamara · rectangle certificate](https://github.com/timClicks/turmite-autoresearch/blob/a9dfa4db41fd804621538207b652c955bd8db982/experiments/archive/2026-10-highway-decider/results/decide_all.csv#L2361)

**Drawing.** Earlier rule report. **Ordered traversal.** Earlier rule report. The cited report identifies the same deterministic blank start or a proved opening that fixes its path. This row credits that report for the highway.

**Proof.** Survey certificate. The first full event above passes the forward-ray check from a blank replay. [Proof records](../../data/proof-records.json) · [Verification method](../../METHODS.md) · [Every departure of one period](../../data/traces/LLRRLRLRRLLR.csv)

[Open this rule in the atlas](https://lcww1.github.io/turmite-highway-atlas/#LLRRLRLRRLLR) · [Browse the catalogue](../../catalogue/)

<!-- claim-evidence -->
## Check the evidence

Find `LLRRLRLRRLLR/highway`, `LLRRLRLRRLLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRRLRLRRLLR` in the evidence tables.

`python3 tools/evidence.py LLRRLRLRRLLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRRLRLRRLLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRRLRLRRLLR 46 -1 -1 54889
```
<!-- /claim-evidence -->
