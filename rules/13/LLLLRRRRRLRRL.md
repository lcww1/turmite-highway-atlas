# LLLLRRRRRLRRL

![Head path of LLLLRRRRRLRRL over twelve periods and an enlargement of one period](../../images/LLLLRRRRRLRRL.png)

| From the blank start | Physical moves |
|---|---:|
| First periodic position | 7,920,241 |
| First periodic position and incoming heading | 7,920,242 |
| First periodic position, heading and read/write event | 7,920,242 |
| Least period | 70 |

Every 70 moves the ant advances **(-1, +1)** in (east, north) coordinates. The orange path is one period. Open and filled circles mark the start and finish of each panel.

**Rule determination. Apparently novel.** No earlier blank-start highway determination for this literal word or its mirror was located in the sources reviewed. McNamara’s earlier morphology scan recorded a board exit without a period. [Volunteer rule 4,623 · ID 0](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=4623&fields=895) · [McNamara · earlier board exit](https://github.com/timClicks/turmite-autoresearch/blob/a9dfa4db41fd804621538207b652c955bd8db982/experiments/archive/2026-10-rulepat/results/census_scan.csv#L7689)

**Drawing.** Earlier footprint. **Ordered traversal.** Earlier traversal. Langton’s Ant Project recorded rule 1,969,648 on 2020-05-23. Its certified replay follows the same 70 turns per period, allowing a change of starting step and a mirror. [Earlier numbered rule](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=1969648&fields=895) [Shape comparison and scope](../../SHAPES.md)

**Proof.** Survey certificate. The first full event above passes the forward-ray check from a blank replay. [Proof records](../../data/proof-records.json) · [Verification method](../../METHODS.md) · [Every departure of one period](../../data/traces/LLLLRRRRRLRRL.csv)

[Open this rule in the atlas](https://lcww1.github.io/turmite-highway-atlas/#LLLLRRRRRLRRL) · [Browse the catalogue](../../catalogue/)

<!-- claim-evidence -->
## Check the evidence

Find `LLLLRRRRRLRRL/highway`, `LLLLRRRRRLRRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLLRRRRRLRRL` in the evidence tables.

`python3 tools/evidence.py LLLLRRRRRLRRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLLRRRRRLRRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLLRRRRRLRRL 70 -1 1 7920242
```
<!-- /claim-evidence -->
