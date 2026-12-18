# LLLLRRRL

![Head path of LLLLRRRL over twelve periods and an enlargement of one period](../../images/LLLLRRRL.png)

| From the blank start | Physical moves |
|---|---:|
| First periodic position | 55,908 |
| First periodic position and incoming heading | 55,909 |
| First periodic position, heading and read/write event | 55,912 |
| Least period | 532 |

Every 532 moves the ant advances **(-2, +2)** in (east, north) coordinates. The plate begins at the first full event.

**Rule determination. Previously reported.** The volunteer database dates this record to 2019-04-19. The June 2023 volunteer map assigns numbered rule 143 to highway 19. Tim McNamara independently recorded the same path onset, period and displacement for RRRRLLLR. [Langton’s Ant Project · rule 143, highway 19](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=143&fields=895) · [McNamara · rectangle certificate](https://github.com/timClicks/turmite-autoresearch/blob/a9dfa4db41fd804621538207b652c955bd8db982/experiments/archive/2026-10-highway-decider/results/decide_all.csv#L201)

**Drawing. Earlier footprint. Ordered traversal. Earlier traversal.** This drawing first appears on an atlas plate in v1.2.0 under LLLLRRRL. McNamara published the same ordered turn cycle for the mirrored rule. [Published turn cycle](https://github.com/timClicks/turmite-autoresearch/blob/a9dfa4db41fd804621538207b652c955bd8db982/experiments/archive/2026-10-highway-preconditions/results/seeds.tsv#L30) · [Drawing representative LLLLRRRL](../../rules/08/LLLLRRRL.md) · [Ten drawings added in v1.2.0](../../catalogue/short-highways.md)

**Proof.** A replay of this literal word from blank certifies propagation at move 68,628. Reversing to the last failed comparisons gives the three onsets above. A second propagation check starts at the first full event. [One period of physical departures](../../data/traces/LLLLRRRL.csv) · [Proof record](../../data/proof-records.json) · [Verification method](../../METHODS.md)

[Open this rule in the atlas](https://lcww1.github.io/turmite-highway-atlas/#LLLLRRRL) · [Browse the catalogue](../../catalogue/)

<!-- claim-evidence -->
## Check the evidence

Find `LLLLRRRL/highway`, `LLLLRRRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLLRRRL` in the evidence tables.

`python3 tools/evidence.py LLLLRRRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLLRRRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLLRRRL 532 -2 2 55912
```
<!-- /claim-evidence -->
