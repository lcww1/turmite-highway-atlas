# LLRRRLLL

![Head path of LLRRRLLL over twelve periods and an enlargement of one period](../../images/LLRRRLLL.png)

| From the blank start | Physical moves |
|---|---:|
| First periodic position | 1,543,280 |
| First periodic position and incoming heading | 1,543,281 |
| First periodic position, heading and read/write event | 1,543,281 |
| Least period | 248 |

Every 248 moves the ant advances **(+2, -2)** in (east, north) coordinates. The plate begins at the first full event.

**Rule determination. Previously reported.** The volunteer database dates this record to 2019-04-19. The June 2023 volunteer map assigns numbered rule 227 to highway 30. Tim McNamara independently recorded the same path onset, period and displacement for RRLLLRRR. [Langton’s Ant Project · rule 227, highway 30](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=227&fields=895) · [McNamara · rectangle certificate](https://github.com/timClicks/turmite-autoresearch/blob/a9dfa4db41fd804621538207b652c955bd8db982/experiments/archive/2026-10-highway-decider/results/decide_all.csv#L249)

**Drawing. Earlier footprint. Ordered traversal. Earlier traversal.** This drawing first appears on an atlas plate in v1.2.0 under LLRRRLLL. McNamara published the same ordered turn cycle for the mirrored rule. [Published turn cycle](https://github.com/timClicks/turmite-autoresearch/blob/a9dfa4db41fd804621538207b652c955bd8db982/experiments/archive/2026-10-highway-preconditions/results/seeds.tsv#L37) · [Drawing representative LLRRRLLL](../../rules/08/LLRRRLLL.md) · [Ten drawings added in v1.2.0](../../catalogue/short-highways.md)

**Proof.** A replay of this literal word from blank certifies propagation at move 1,777,912. Reversing to the last failed comparisons gives the three onsets above. A second propagation check starts at the first full event. [One period of physical departures](../../data/traces/LLRRRLLL.csv) · [Proof record](../../data/proof-records.json) · [Verification method](../../METHODS.md)

[Open this rule in the atlas](https://lcww1.github.io/turmite-highway-atlas/#LLRRRLLL) · [Browse the catalogue](../../catalogue/)

<!-- claim-evidence -->
## Check the evidence

Find `LLRRRLLL/highway`, `LLRRRLLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRRRLLL` in the evidence tables.

`python3 tools/evidence.py LLRRRLLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRRRLLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRRRLLL 248 2 -2 1543281
```
<!-- /claim-evidence -->
