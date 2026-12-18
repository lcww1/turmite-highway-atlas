# LLLLLLRRRRLRL

![Head path of LLLLLLRRRRLRL over twelve periods and an enlargement of one period](../../images/LLLLLLRRRRLRL.png)

| From the blank start | Physical moves |
|---|---:|
| First periodic position | 210 |
| First periodic position and incoming heading | 211 |
| First periodic position, heading and read/write event | 233 |
| Least period | 180 |

Every 180 moves the ant advances **(+2, +2)** in (east, north) coordinates. The orange path is one period. Open and filled circles mark the start and finish of each panel.

**Rule determination. Apparently novel.** No earlier blank-start highway determination for this literal word or its mirror was located in the sources reviewed. McNamara’s earlier morphology scan recorded a board exit without a period. [Volunteer rule 5,183 · ID 0](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=5183&fields=895) · [McNamara · earlier board exit](https://github.com/timClicks/turmite-autoresearch/blob/a9dfa4db41fd804621538207b652c955bd8db982/experiments/archive/2026-10-rulepat/results/census_scan.csv#L8069)

**Drawing.** Earlier footprint. **Ordered traversal.** Earlier traversal. Langton’s Ant Project recorded rule 527,296 on 2020-04-15. Its certified replay follows the same 180 turns per period, allowing a change of starting step and a mirror. [Earlier numbered rule](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=527296&fields=895) [Shape comparison and scope](../../SHAPES.md)

**Proof.** Survey certificate. The first full event above passes the forward-ray check from a blank replay. [Proof records](../../data/proof-records.json) · [Verification method](../../METHODS.md) · [Every departure of one period](../../data/traces/LLLLLLRRRRLRL.csv)

[Open this rule in the atlas](https://lcww1.github.io/turmite-highway-atlas/#LLLLLLRRRRLRL) · [Browse the catalogue](../../catalogue/)

<!-- claim-evidence -->
## Check the evidence

Find `LLLLLLRRRRLRL/highway`, `LLLLLLRRRRLRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLLLLRRRRLRL` in the evidence tables.

`python3 tools/evidence.py LLLLLLRRRRLRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLLLLRRRRLRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLLLLRRRRLRL 180 2 2 233
```
<!-- /claim-evidence -->
