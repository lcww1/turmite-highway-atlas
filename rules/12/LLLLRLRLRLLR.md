# LLLLRLRLRLLR

![Head path of LLLLRLRLRLLR over twelve periods and an enlargement of one period](../../images/LLLLRLRLRLLR.png)

| From the blank start | Physical moves |
|---|---:|
| First periodic position | 69,891 |
| First periodic position and incoming heading | 69,892 |
| First periodic position, heading and read/write event | 69,892 |
| Least period | 66 |

Every 66 moves the ant advances **(-1, +1)** in (east, north) coordinates. The orange path is one period. Open and filled circles mark the start and finish of each panel.

**Rule determination. Previously reported.** The volunteer rule map assigns this literal start (or its whole-word mirror) to highway 38 by June 2023. [Langton’s Ant Project · rule 2,384, highway 38](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=2384&fields=895) · [McNamara · rectangle certificate](https://github.com/timClicks/turmite-autoresearch/blob/a9dfa4db41fd804621538207b652c955bd8db982/experiments/archive/2026-10-highway-decider/results/decide_all.csv#L2403)

**Drawing.** Earlier rule report. **Ordered traversal.** Earlier rule report. The cited report identifies the same deterministic blank start or a proved opening that fixes its path. This row credits that report for the highway.

**Proof.** Survey certificate. The first full event above passes the forward-ray check from a blank replay. [Proof records](../../data/proof-records.json) · [Verification method](../../METHODS.md) · [Every departure of one period](../../data/traces/LLLLRLRLRLLR.csv)

[Open this rule in the atlas](https://lcww1.github.io/turmite-highway-atlas/#LLLLRLRLRLLR) · [Browse the catalogue](../../catalogue/)

<!-- claim-evidence -->
## Check the evidence

Find `LLLLRLRLRLLR/highway`, `LLLLRLRLRLLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLLRLRLRLLR` in the evidence tables.

`python3 tools/evidence.py LLLLRLRLRLLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLLRLRLRLLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLLRLRLRLLR 66 -1 1 69892
```
<!-- /claim-evidence -->
