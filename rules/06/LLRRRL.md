# LLRRRL

![Head path of LLRRRL over twelve periods and an enlargement of one period](../../images/LLRRRL.png)

| From the blank start | Physical moves |
|---|---:|
| First periodic position | 64,416,367 |
| First periodic position and incoming heading | 64,416,368 |
| First periodic position, heading and read/write event | 64,416,371 |
| Least period | 896 |

Every 896 moves the ant advances **(-4, -4)** in (east, north) coordinates. The plate begins at the first full event.

**Rule determination. Previously reported.** The volunteer database dates this record to 2019-07-14. The June 2023 volunteer map assigns numbered rule 35 to highway 35. Tim McNamara independently recorded the same path onset, period and displacement for RRLLLR. [Langton’s Ant Project · rule 35, highway 35](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=35&fields=895) · [McNamara · rectangle certificate](https://github.com/timClicks/turmite-autoresearch/blob/a9dfa4db41fd804621538207b652c955bd8db982/experiments/archive/2026-10-highway-decider/results/decide_all.csv#L63)

**Drawing. Earlier footprint. Ordered traversal. Earlier traversal.** This drawing first appears on an atlas plate in v1.2.0 under LLRRRL. McNamara published the same ordered turn cycle for the mirrored rule. [Published turn cycle](https://github.com/timClicks/turmite-autoresearch/blob/a9dfa4db41fd804621538207b652c955bd8db982/experiments/archive/2026-10-highway-preconditions/results/seeds.tsv#L9) · [Drawing representative LLRRRL](../../rules/06/LLRRRL.md) · [Ten drawings added in v1.2.0](../../catalogue/short-highways.md)

**Proof.** A replay of this literal word from blank certifies propagation at move 64,684,928. Reversing to the last failed comparisons gives the three onsets above. A second propagation check starts at the first full event. [One period of physical departures](../../data/traces/LLRRRL.csv) · [Proof record](../../data/proof-records.json) · [Verification method](../../METHODS.md)

[Open this rule in the atlas](https://lcww1.github.io/turmite-highway-atlas/#LLRRRL) · [Browse the catalogue](../../catalogue/)

<!-- claim-evidence -->
## Check the evidence

Find `LLRRRL/highway`, `LLRRRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRRRL` in the evidence tables.

`python3 tools/evidence.py LLRRRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRRRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRRRL 896 -4 -4 64416371
```
<!-- /claim-evidence -->
