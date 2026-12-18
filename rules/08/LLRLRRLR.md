# LLRLRRLR

![Head path of LLRLRRLR over twelve periods and an enlargement of one period](../../images/LLRLRRLR.png)

| From the blank start | Physical moves |
|---|---:|
| First periodic position | 57,230,891 |
| First periodic position and incoming heading | 57,230,892 |
| First periodic position, heading and read/write event | 57,230,892 |
| Least period | 1,000 |

Every 1,000 moves the ant advances **(+6, -6)** in (east, north) coordinates. The plate begins at the first full event.

**Rule determination. Previously reported.** The volunteer database dates this record to 2019-04-19. The June 2023 volunteer map assigns numbered rule 180 to highway 40. Tim McNamara independently recorded the same path onset, period and displacement for RRLRLLRL. [Langton’s Ant Project · rule 180, highway 40](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=180&fields=895) · [McNamara · rectangle certificate](https://github.com/timClicks/turmite-autoresearch/blob/a9dfa4db41fd804621538207b652c955bd8db982/experiments/archive/2026-10-highway-decider/results/decide_all.csv#L165)

**Drawing. Earlier footprint. Ordered traversal. Earlier traversal.** This drawing first appears on an atlas plate in v1.2.0 under LLRLRRLR. McNamara published the same ordered turn cycle for the mirrored rule. [Published turn cycle](https://github.com/timClicks/turmite-autoresearch/blob/a9dfa4db41fd804621538207b652c955bd8db982/experiments/archive/2026-10-highway-preconditions/results/seeds.tsv#L26) · [Drawing representative LLRLRRLR](../../rules/08/LLRLRRLR.md) · [Ten drawings added in v1.2.0](../../catalogue/short-highways.md)

**Proof.** A replay of this literal word from blank certifies propagation at move 57,515,611. Reversing to the last failed comparisons gives the three onsets above. A second propagation check starts at the first full event. [One period of physical departures](../../data/traces/LLRLRRLR.csv) · [Proof record](../../data/proof-records.json) · [Verification method](../../METHODS.md)

[Open this rule in the atlas](https://lcww1.github.io/turmite-highway-atlas/#LLRLRRLR) · [Browse the catalogue](../../catalogue/)

<!-- claim-evidence -->
## Check the evidence

Find `LLRLRRLR/highway`, `LLRLRRLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRLRRLR` in the evidence tables.

`python3 tools/evidence.py LLRLRRLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRLRRLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRLRRLR 1000 6 -6 57230892
```
<!-- /claim-evidence -->
