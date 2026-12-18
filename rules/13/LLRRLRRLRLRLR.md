# LLRRLRRLRLRLR

![Head path of LLRRLRRLRLRLR over twelve periods and an enlargement of one period](../../images/LLRRLRRLRLRLR.png)

| From the blank start | Physical moves |
|---|---:|
| First periodic position | 4,146,614 |
| First periodic position and incoming heading | 4,146,615 |
| First periodic position, heading and read/write event | 4,146,620 |
| Least period | 116 |

Every 116 moves the ant advances **(+0, -2)** in (east, north) coordinates. The orange path is one period. Open and filled circles mark the start and finish of each panel.

**Rule determination. Apparently novel.** No earlier blank-start highway determination for this literal word or its mirror was located in the sources reviewed. McNamara’s earlier morphology scan recorded a board exit without a period. [Volunteer rule 5,484 · ID 0](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=5484&fields=895) · [McNamara · earlier board exit](https://github.com/timClicks/turmite-autoresearch/blob/a9dfa4db41fd804621538207b652c955bd8db982/experiments/archive/2026-10-rulepat/results/census_scan.csv#L6442)

**Drawing.** Earlier footprint. **Ordered traversal.** Earlier traversal. Langton’s Ant Project recorded rule 365,932 on 2020-02-16. Its certified replay follows the same 116 turns per period, allowing a change of starting step and a mirror. [Earlier numbered rule](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=365932&fields=895) [Shape comparison and scope](../../SHAPES.md)

**Proof.** Survey certificate. The first full event above passes the forward-ray check from a blank replay. [Proof records](../../data/proof-records.json) · [Verification method](../../METHODS.md) · [Every departure of one period](../../data/traces/LLRRLRRLRLRLR.csv)

[Open this rule in the atlas](https://lcww1.github.io/turmite-highway-atlas/#LLRRLRRLRLRLR) · [Browse the catalogue](../../catalogue/)

<!-- claim-evidence -->
## Check the evidence

Find `LLRRLRRLRLRLR/highway`, `LLRRLRRLRLRLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRRLRRLRLRLR` in the evidence tables.

`python3 tools/evidence.py LLRRLRRLRLRLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRRLRRLRLRLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRRLRRLRLRLR 116 0 -2 4146620
```
<!-- /claim-evidence -->
