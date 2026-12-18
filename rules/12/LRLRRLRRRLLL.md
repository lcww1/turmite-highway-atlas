# LRLRRLRRRLLL

![Head path of LRLRRLRRRLLL over twelve periods and an enlargement of one period](../../images/LRLRRLRRRLLL.png)

| From the blank start | Physical moves |
|---|---:|
| First periodic position | 76,523,192 |
| First periodic position and incoming heading | 76,523,193 |
| First periodic position, heading and read/write event | 76,523,196 |
| Least period | 314 |

Every 314 moves the ant advances **(+3, -1)** in (east, north) coordinates. The orange path is one period. Open and filled circles mark the start and finish of each panel.

**Rule determination. Previously reported.** The earlier record for the mirror RLRLLRLLLRRR gives period 314 and the corresponding signed displacement. [McNamara · rectangle certificate](https://github.com/timClicks/turmite-autoresearch/blob/a9dfa4db41fd804621538207b652c955bd8db982/experiments/archive/2026-10-highway-decider/results/decide_all.csv#L3171)

**Drawing.** Earlier rule report. **Ordered traversal.** Earlier rule report. The cited report identifies the same deterministic blank start or a proved opening that fixes its path. This row credits that report for the highway.

**Proof.** Survey certificate. The first full event above passes the forward-ray check from a blank replay. [Proof records](../../data/proof-records.json) · [Verification method](../../METHODS.md) · [Every departure of one period](../../data/traces/LRLRRLRRRLLL.csv)

[Open this rule in the atlas](https://lcww1.github.io/turmite-highway-atlas/#LRLRRLRRRLLL) · [Browse the catalogue](../../catalogue/)

<!-- claim-evidence -->
## Check the evidence

Find `LRLRRLRRRLLL/highway`, `LRLRRLRRRLLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLRRLRRRLLL` in the evidence tables.

`python3 tools/evidence.py LRLRRLRRRLLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLRRLRRRLLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLRRLRRRLLL 314 3 -1 76523196
```
<!-- /claim-evidence -->
