# LLRRRLLLLRLLR

![Head path of LLRRRLLLLRLLR over twelve periods and an enlargement of one period](../../images/LLRRRLLLLRLLR.png)

| From the blank start | Physical moves |
|---|---:|
| First periodic position | 465,360 |
| First periodic position and incoming heading | 465,361 |
| First periodic position, heading and read/write event | 465,413 |
| Least period | 148 |

Every 148 moves the ant advances **(+2, -2)** in (east, north) coordinates. The orange path is one period. Open and filled circles mark the start and finish of each panel.

**Rule determination. Apparently novel.** No earlier blank-start highway determination for this literal word or its mirror was located in the sources reviewed. McNamara’s earlier morphology scan recorded a board exit without a period. [Volunteer rule 4,636 · ID 0](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=4636&fields=895) · [McNamara · earlier board exit](https://github.com/timClicks/turmite-autoresearch/blob/a9dfa4db41fd804621538207b652c955bd8db982/experiments/archive/2026-10-rulepat/results/census_scan.csv#L6390)

**Drawing.** Earlier footprint. **Ordered traversal.** Earlier traversal. Langton’s Ant Project recorded rule 234,012 on 2020-02-02. Its certified replay follows the same 148 turns per period, allowing a change of starting step and a mirror. [Earlier numbered rule](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=234012&fields=895) [Shape comparison and scope](../../SHAPES.md)

**Proof.** Survey certificate. The first full event above passes the forward-ray check from a blank replay. [Proof records](../../data/proof-records.json) · [Verification method](../../METHODS.md) · [Every departure of one period](../../data/traces/LLRRRLLLLRLLR.csv)

[Open this rule in the atlas](https://lcww1.github.io/turmite-highway-atlas/#LLRRRLLLLRLLR) · [Browse the catalogue](../../catalogue/)

<!-- claim-evidence -->
## Check the evidence

Find `LLRRRLLLLRLLR/highway`, `LLRRRLLLLRLLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRRRLLLLRLLR` in the evidence tables.

`python3 tools/evidence.py LLRRRLLLLRLLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRRRLLLLRLLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRRRLLLLRLLR 148 2 -2 465413
```
<!-- /claim-evidence -->
