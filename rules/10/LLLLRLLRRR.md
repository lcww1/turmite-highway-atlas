# LLLLRLLRRR

![Head path of LLLLRLLRRR over twelve periods and an enlargement of one period](../../images/LLLLRLLRRR.png)

| From the blank start | Physical moves |
|---|---:|
| First periodic position | 167,486,677 |
| First periodic position and incoming heading | 167,486,678 |
| First periodic position, heading and read/write event | 167,486,690 |
| Least period | 940 |

Every 940 moves the ant advances **(-4, +4)** in (east, north) coordinates. The orange path is one period. Open and filled circles mark the start and finish of each panel.

**Rule determination. Previously reported.** The volunteer rule map assigns this literal start (or its whole-word mirror) to highway 146 by June 2023. [Langton’s Ant Project · rule 912, highway 146](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=912&fields=895) · [McNamara · larger-board replay](https://github.com/timClicks/turmite-autoresearch/blob/a9dfa4db41fd804621538207b652c955bd8db982/experiments/active/2026-11-late-highway-1e8-board-check/results/recheck_65536/RRRRLRRLLL.csv#L2)

**Drawing.** Earlier rule report. **Ordered traversal.** Earlier rule report. The cited report identifies the same deterministic blank start or a proved opening that fixes its path. This row credits that report for the highway.

**Proof.** Survey certificate. The first full event above passes the forward-ray check from a blank replay. [Proof records](../../data/proof-records.json) · [Verification method](../../METHODS.md) · [Every departure of one period](../../data/traces/LLLLRLLRRR.csv)

[Open this rule in the atlas](https://lcww1.github.io/turmite-highway-atlas/#LLLLRLLRRR) · [Browse the catalogue](../../catalogue/)

<!-- claim-evidence -->
## Check the evidence

Find `LLLLRLLRRR/highway`, `LLLLRLLRRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLLRLLRRR` in the evidence tables.

`python3 tools/evidence.py LLLLRLLRRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLLRLLRRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLLRLLRRR 940 -4 4 167486690
```
<!-- /claim-evidence -->
