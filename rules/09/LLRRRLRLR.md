# LLRRRLRLR

![Head path of LLRRRLRLR over twelve periods and an enlargement of one period](../../images/LLRRRLRLR.png)

| From the blank start | Physical moves |
|---|---:|
| First periodic position | 81,400,137,460 |
| First periodic position and incoming heading | 81,400,137,461 |
| First periodic position, heading and read/write event | 81,400,137,461 |
| Least period | 17,552 |

Every 17,552 moves the ant advances **(-42, -42)** in (east, north) coordinates. The orange path is one period. Open and filled circles mark the start and finish of each panel.

**Rule determination. Previously reported.** The earlier record for the mirror RRLLLRLRL gives period 17,552 and the corresponding signed displacement. [McNamara · larger-board replay](https://github.com/timClicks/turmite-autoresearch/blob/a9dfa4db41fd804621538207b652c955bd8db982/experiments/archive/2026-10-b5-late-highways/results/confirm_p17552_grid65536.csv#L2)

**Drawing.** Earlier rule report. **Ordered traversal.** Earlier rule report. The cited report identifies the same deterministic blank start or a proved opening that fixes its path. This row credits that report for the highway.

**Proof.** Long-period certificate. The first full event above passes the forward-ray check from a blank replay. [Proof records](../../data/proof-records.json) · [Verification method](../../METHODS.md) · [Every departure of one period](../../data/traces/LLRRRLRLR.csv)

[Open this rule in the atlas](https://lcww1.github.io/turmite-highway-atlas/#LLRRRLRLR) · [Browse the catalogue](../../catalogue/)

<!-- claim-evidence -->
## Check the evidence

Find `LLRRRLRLR/highway`, `LLRRRLRLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRRRLRLR` in the evidence tables.

`python3 tools/evidence.py LLRRRLRLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRRRLRLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRRRLRLR 17552 -42 -42 81400137461
```
<!-- /claim-evidence -->
