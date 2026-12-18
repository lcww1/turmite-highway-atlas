# LLLRRLLR

![Head path of LLLRRLLR over twelve periods and an enlargement of one period](../../images/LLLRRLLR.png)

| From the blank start | Physical moves |
|---|---:|
| First periodic position | 34,895,126 |
| First periodic position and incoming heading | 34,895,127 |
| First periodic position, heading and read/write event | 34,895,233 |
| Least period | 118 |

Every 118 moves the ant advances **(-1, -1)** in (east, north) coordinates. The plate begins at the first full event.

**Rule determination. Previously reported.** The volunteer database dates this record to 2019-04-19. The June 2023 volunteer map assigns numbered rule 152 to highway 24. Tim McNamara independently recorded the same path onset, period and displacement for RRRLLRRL. [Langton’s Ant Project · rule 152, highway 24](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=152&fields=895) · [McNamara · rectangle certificate](https://github.com/timClicks/turmite-autoresearch/blob/a9dfa4db41fd804621538207b652c955bd8db982/experiments/archive/2026-10-highway-decider/results/decide_all.csv#L183)

**Drawing. Earlier footprint. Ordered traversal. Earlier traversal.** This drawing first appears on an atlas plate in v1.2.0 under LLLRRRL. McNamara published the same ordered turn cycle for the mirrored rule. [Published turn cycle](https://github.com/timClicks/turmite-autoresearch/blob/a9dfa4db41fd804621538207b652c955bd8db982/experiments/archive/2026-10-highway-preconditions/results/seeds.tsv#L28) · [Drawing representative LLLRRRL](../../rules/07/LLLRRRL.md) · [Ten drawings added in v1.2.0](../../catalogue/short-highways.md)

**Proof.** A replay of this literal word from blank certifies propagation at move 35,041,398. Reversing to the last failed comparisons gives the three onsets above. A second propagation check starts at the first full event. [One period of physical departures](../../data/traces/LLLRRLLR.csv) · [Proof record](../../data/proof-records.json) · [Verification method](../../METHODS.md)

[Open this rule in the atlas](https://lcww1.github.io/turmite-highway-atlas/#LLLRRLLR) · [Browse the catalogue](../../catalogue/)

<!-- claim-evidence -->
## Check the evidence

Find `LLLRRLLR/highway`, `LLLRRLLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLRRLLR` in the evidence tables.

`python3 tools/evidence.py LLLRRLLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLRRLLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLRRLLR 118 -1 -1 34895233
```
<!-- /claim-evidence -->
