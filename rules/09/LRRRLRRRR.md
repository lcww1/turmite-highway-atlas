# LRRRLRRRR

![Head path of LRRRLRRRR over twelve periods and an enlargement of one period](../../images/LRRRLRRRR.png)

| From the blank start | Physical moves |
|---|---:|
| First periodic position | 33,024,051,963 |
| First periodic position and incoming heading | 33,024,051,964 |
| First periodic position, heading and read/write event | 33,024,051,964 |
| Least period | 832 |

Every 832 moves the ant advances **(+4, -4)** in (east, north) coordinates. The orange path is one period. Open and filled circles mark the start and finish of each panel.

**Rule determination. Previously reported.** The earlier record for the mirror RLLLRLLLL gives period 832 and the corresponding signed displacement. [McNamara · larger-board replay](https://github.com/timClicks/turmite-autoresearch/blob/a9dfa4db41fd804621538207b652c955bd8db982/experiments/archive/2026-10-late-highway-board-check/results/recheck/RLLLRLLLL.csv#L2)

**Drawing.** Earlier rule report. **Ordered traversal.** Earlier rule report. The cited report identifies the same deterministic blank start or a proved opening that fixes its path. This row credits that report for the highway.

**Proof.** Survey certificate. The first full event above passes the forward-ray check from a blank replay. [Proof records](../../data/proof-records.json) · [Verification method](../../METHODS.md) · [Every departure of one period](../../data/traces/LRRRLRRRR.csv)

[Open this rule in the atlas](https://lcww1.github.io/turmite-highway-atlas/#LRRRLRRRR) · [Browse the catalogue](../../catalogue/)

<!-- claim-evidence -->
## Check the evidence

Find `LRRRLRRRR/highway`, `LRRRLRRRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRRRLRRRR` in the evidence tables.

`python3 tools/evidence.py LRRRLRRRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRRRLRRRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRRRLRRRR 832 4 -4 33024051964
```
<!-- /claim-evidence -->
