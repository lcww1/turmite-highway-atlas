# LLRLRLRRLL

![Head path of LLRLRLRRLL over twelve periods and an enlargement of one period](../../images/LLRLRLRRLL.png)

| From the blank start | Physical moves |
|---|---:|
| First periodic position | 900,683,144 |
| First periodic position and incoming heading | 900,683,145 |
| First periodic position, heading and read/write event | 900,683,146 |
| Least period | 332 |

Every 332 moves the ant advances **(+2, -2)** in (east, north) coordinates. The orange path is one period. Open and filled circles mark the start and finish of each panel.

**Rule determination. Previously reported.** The earlier record for the mirror RRLRLRLLRR gives period 332 and the corresponding signed displacement. [McNamara · larger-board replay](https://github.com/timClicks/turmite-autoresearch/blob/a9dfa4db41fd804621538207b652c955bd8db982/experiments/active/2026-11-late-highway-1e8-board-check/results/recheck_65536/RRLRLRLLRR.csv#L2)

**Drawing.** Earlier rule report. **Ordered traversal.** Earlier rule report. The cited report identifies the same deterministic blank start or a proved opening that fixes its path. This row credits that report for the highway.

**Proof.** Survey certificate. The first full event above passes the forward-ray check from a blank replay. [Proof records](../../data/proof-records.json) · [Verification method](../../METHODS.md) · [Every departure of one period](../../data/traces/LLRLRLRRLL.csv)

[Open this rule in the atlas](https://lcww1.github.io/turmite-highway-atlas/#LLRLRLRRLL) · [Browse the catalogue](../../catalogue/)

<!-- claim-evidence -->
## Check the evidence

Find `LLRLRLRRLL/highway`, `LLRLRLRRLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRLRLRRLL` in the evidence tables.

`python3 tools/evidence.py LLRLRLRRLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRLRLRRLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRLRLRRLL 332 2 -2 900683146
```
<!-- /claim-evidence -->
