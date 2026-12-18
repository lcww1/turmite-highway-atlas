# LLRLLLRR

![Head path of LLRLLLRR over twelve periods and an enlargement of one period](../../images/LLRLLLRR.png)

| From the blank start | Physical moves |
|---|---:|
| First periodic position | 2,832 |
| First periodic position and incoming heading | 2,833 |
| First periodic position, heading and read/write event | 2,834 |
| Least period | 216 |

Every 216 moves the ant advances **(+2, -2)** in (east, north) coordinates. The plate begins at the first full event.

**Rule determination. Previously reported.** The volunteer database dates this record to 2019-04-19. The June 2023 volunteer map assigns numbered rule 196 to highway 23. Tim McNamara independently recorded the same path onset, period and displacement for RRLRRRLL. [Langton’s Ant Project · rule 196, highway 23](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=196&fields=895) · [McNamara · rectangle certificate](https://github.com/timClicks/turmite-autoresearch/blob/a9dfa4db41fd804621538207b652c955bd8db982/experiments/archive/2026-10-highway-decider/results/decide_all.csv#L159)

**Drawing. Earlier footprint. Ordered traversal. Earlier traversal.** This drawing first appears on an atlas plate in v1.2.0 under LRLLRRL. McNamara published the same ordered turn cycle for the mirrored rule. [Published turn cycle](https://github.com/timClicks/turmite-autoresearch/blob/a9dfa4db41fd804621538207b652c955bd8db982/experiments/archive/2026-10-highway-preconditions/results/seeds.tsv#L25) · [Drawing representative LRLLRRL](../../rules/07/LRLLRRL.md) · [Ten drawings added in v1.2.0](../../catalogue/short-highways.md)

**Proof.** A replay of this literal word from blank certifies propagation at move 3,672. Reversing to the last failed comparisons gives the three onsets above. A second propagation check starts at the first full event. [One period of physical departures](../../data/traces/LLRLLLRR.csv) · [Proof record](../../data/proof-records.json) · [Verification method](../../METHODS.md)

[Open this rule in the atlas](https://lcww1.github.io/turmite-highway-atlas/#LLRLLLRR) · [Browse the catalogue](../../catalogue/)

<!-- claim-evidence -->
## Check the evidence

Find `LLRLLLRR/highway`, `LLRLLLRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRLLLRR` in the evidence tables.

`python3 tools/evidence.py LLRLLLRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRLLLRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRLLLRR 216 2 -2 2834
```
<!-- /claim-evidence -->
