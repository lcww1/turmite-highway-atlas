# LLLRRRL

![Head path of LLLRRRL over twelve periods and an enlargement of one period](../../images/LLLRRRL.png)

| From the blank start | Physical moves |
|---|---:|
| First periodic position | 5,705 |
| First periodic position and incoming heading | 5,706 |
| First periodic position, heading and read/write event | 5,716 |
| Least period | 268 |

Every 268 moves the ant advances **(-2, +2)** in (east, north) coordinates. The plate begins at the first full event.

**Rule determination. Previously reported.** The volunteer database dates this record to 2019-04-19. The June 2023 volunteer map assigns numbered rule 71 to highway 10. Tim McNamara independently recorded the same path onset, period and displacement for RRRLLLR. [Langton’s Ant Project · rule 71, highway 10](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=71&fields=895) · [McNamara · rectangle certificate](https://github.com/timClicks/turmite-autoresearch/blob/a9dfa4db41fd804621538207b652c955bd8db982/experiments/archive/2026-10-highway-decider/results/decide_all.csv#L99)

**Drawing. Earlier footprint. Ordered traversal. Earlier traversal.** This drawing first appears on an atlas plate in v1.2.0 under LLLRRRL. McNamara published the same ordered turn cycle for the mirrored rule. [Published turn cycle](https://github.com/timClicks/turmite-autoresearch/blob/a9dfa4db41fd804621538207b652c955bd8db982/experiments/archive/2026-10-highway-preconditions/results/seeds.tsv#L15) · [Drawing representative LLLRRRL](../../rules/07/LLLRRRL.md) · [Ten drawings added in v1.2.0](../../catalogue/short-highways.md)

**Proof.** A replay of this literal word from blank certifies propagation at move 8,844. Reversing to the last failed comparisons gives the three onsets above. A second propagation check starts at the first full event. [One period of physical departures](../../data/traces/LLLRRRL.csv) · [Proof record](../../data/proof-records.json) · [Verification method](../../METHODS.md)

[Open this rule in the atlas](https://lcww1.github.io/turmite-highway-atlas/#LLLRRRL) · [Browse the catalogue](../../catalogue/)

<!-- claim-evidence -->
## Check the evidence

Find `LLLRRRL/highway`, `LLLRRRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLRRRL` in the evidence tables.

`python3 tools/evidence.py LLLRRRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLRRRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLRRRL 268 -2 2 5716
```
<!-- /claim-evidence -->
