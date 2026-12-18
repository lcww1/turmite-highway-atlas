# LRLRRLRR

![Head path of LRLRRLRR over twelve periods and an enlargement of one period](../../images/LRLRRLRR.png)

| From the blank start | Physical moves |
|---|---:|
| First periodic position | 129,215 |
| First periodic position and incoming heading | 129,216 |
| First periodic position, heading and read/write event | 129,218 |
| Least period | 120 |

Every 120 moves the ant advances **(+2, +2)** in (east, north) coordinates. The plate begins at the first full event.

**Rule determination. Previously reported.** The volunteer database dates this record to 2019-04-19. The June 2023 volunteer map assigns numbered rule 218 to highway 27. Tim McNamara independently recorded the same path onset, period and displacement for RLRLLRLL. [Langton’s Ant Project · rule 218, highway 27](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=218&fields=895) · [McNamara · rectangle certificate](https://github.com/timClicks/turmite-autoresearch/blob/a9dfa4db41fd804621538207b652c955bd8db982/experiments/archive/2026-10-highway-decider/results/decide_all.csv#L153)

**Drawing. Earlier footprint. Ordered traversal. Earlier traversal.** This drawing first appears on an atlas plate in v1.2.0 under LRLRRLRR. McNamara published the same ordered turn cycle for the mirrored rule. [Published turn cycle](https://github.com/timClicks/turmite-autoresearch/blob/a9dfa4db41fd804621538207b652c955bd8db982/experiments/archive/2026-10-highway-preconditions/results/seeds.tsv#L24) · [Drawing representative LRLRRLRR](../../rules/08/LRLRRLRR.md) · [Ten drawings added in v1.2.0](../../catalogue/short-highways.md)

**Proof.** A replay of this literal word from blank certifies propagation at move 245,880. Reversing to the last failed comparisons gives the three onsets above. A second propagation check starts at the first full event. [One period of physical departures](../../data/traces/LRLRRLRR.csv) · [Proof record](../../data/proof-records.json) · [Verification method](../../METHODS.md)

[Open this rule in the atlas](https://lcww1.github.io/turmite-highway-atlas/#LRLRRLRR) · [Browse the catalogue](../../catalogue/)

<!-- claim-evidence -->
## Check the evidence

Find `LRLRRLRR/highway`, `LRLRRLRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLRRLRR` in the evidence tables.

`python3 tools/evidence.py LRLRRLRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLRRLRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLRRLRR 120 2 2 129218
```
<!-- /claim-evidence -->
