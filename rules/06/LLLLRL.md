# LLLLRL

![Head path of LLLLRL over twelve periods and an enlargement of one period](../../images/LLLLRL.png)

| From the blank start | Physical moves |
|---|---:|
| First periodic position | 178,739,152 |
| First periodic position and incoming heading | 178,739,153 |
| First periodic position, heading and read/write event | 178,739,556 |
| Least period | 988 |

Every 988 moves the ant advances **(+4, -4)** in (east, north) coordinates. The plate begins at the first full event.

**Rule determination. Previously reported.** The volunteer database dates this record to 2019-07-14. The June 2023 volunteer map assigns numbered rule 47 to highway 79. Tim McNamara independently recorded the same path onset, period and displacement for RRRRLR. [Langton’s Ant Project · rule 47, highway 79](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=47&fields=895) · [McNamara · billion-move census](https://github.com/timClicks/turmite-autoresearch/blob/a9dfa4db41fd804621538207b652c955bd8db982/research-outputs/data-papers/rule-census/rule_census.csv#L57)

**Drawing. Earlier footprint. Ordered traversal. Earlier traversal.** This drawing first appears on an atlas plate in v1.2.0 under LLLLRL. McNamara published the same ordered turn cycle for the mirrored rule. [Published turn cycle](https://github.com/timClicks/turmite-autoresearch/blob/a9dfa4db41fd804621538207b652c955bd8db982/experiments/archive/2026-10-highway-preconditions/results/seeds.tsv#L557) · [Drawing representative LLLLRL](../../rules/06/LLLLRL.md) · [Ten drawings added in v1.2.0](../../catalogue/short-highways.md)

**Proof.** A replay of this literal word from blank certifies propagation at move 179,074,012. Reversing to the last failed comparisons gives the three onsets above. A second propagation check starts at the first full event. [One period of physical departures](../../data/traces/LLLLRL.csv) · [Proof record](../../data/proof-records.json) · [Verification method](../../METHODS.md)

[Open this rule in the atlas](https://lcww1.github.io/turmite-highway-atlas/#LLLLRL) · [Browse the catalogue](../../catalogue/)

<!-- claim-evidence -->
## Check the evidence

Find `LLLLRL/highway`, `LLLLRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLLRL` in the evidence tables.

`python3 tools/evidence.py LLLLRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLLRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLLRL 988 4 -4 178739556
```
<!-- /claim-evidence -->
