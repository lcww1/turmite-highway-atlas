# LLRRLLR

![Head path of LLRRLLR over twelve periods and an enlargement of one period](../../images/LLRRLLR.png)

| From the blank start | Physical moves |
|---|---:|
| First periodic position | 80,669,024 |
| First periodic position and incoming heading | 80,669,025 |
| First periodic position, heading and read/write event | 80,669,075 |
| Least period | 204 |

Every 204 moves the ant advances **(-2, +2)** in (east, north) coordinates. The plate begins at the first full event.

**Rule determination. Previously reported.** The volunteer database dates this record to 2019-04-19. The June 2023 volunteer map assigns numbered rule 76 to highway 45. Tim McNamara independently recorded the same path onset, period and displacement for RRLLRRL. [Langton’s Ant Project · rule 76, highway 45](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=76&fields=895) · [McNamara · rectangle certificate](https://github.com/timClicks/turmite-autoresearch/blob/a9dfa4db41fd804621538207b652c955bd8db982/experiments/archive/2026-10-highway-decider/results/decide_all.csv#L87)

**Drawing. Earlier footprint. Ordered traversal. Earlier traversal.** This drawing first appears on an atlas plate in v1.2.0 under LLLRRRL. McNamara published the same ordered turn cycle for the mirrored rule. [Published turn cycle](https://github.com/timClicks/turmite-autoresearch/blob/a9dfa4db41fd804621538207b652c955bd8db982/experiments/archive/2026-10-highway-preconditions/results/seeds.tsv#L13) · [Drawing representative LLLRRRL](../../rules/07/LLLRRRL.md) · [Ten drawings added in v1.2.0](../../catalogue/short-highways.md)

**Proof.** A replay of this literal word from blank certifies propagation at move 80,842,956. Reversing to the last failed comparisons gives the three onsets above. A second propagation check starts at the first full event. [One period of physical departures](../../data/traces/LLRRLLR.csv) · [Proof record](../../data/proof-records.json) · [Verification method](../../METHODS.md)

[Open this rule in the atlas](https://lcww1.github.io/turmite-highway-atlas/#LLRRLLR) · [Browse the catalogue](../../catalogue/)

<!-- claim-evidence -->
## Check the evidence

Find `LLRRLLR/highway`, `LLRRLLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRRLLR` in the evidence tables.

`python3 tools/evidence.py LLRRLLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRRLLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRRLLR 204 -2 2 80669075
```
<!-- /claim-evidence -->
