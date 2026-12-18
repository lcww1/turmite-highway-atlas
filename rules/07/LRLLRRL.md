# LRLLRRL

![Head path of LRLLRRL over twelve periods and an enlargement of one period](../../images/LRLLRRL.png)

| From the blank start | Physical moves |
|---|---:|
| First periodic position | 192,626 |
| First periodic position and incoming heading | 192,627 |
| First periodic position, heading and read/write event | 192,632 |
| Least period | 168 |

Every 168 moves the ant advances **(+2, -2)** in (east, north) coordinates. The plate begins at the first full event.

**Rule determination. Previously reported.** The volunteer database dates this record to 2019-04-19. The June 2023 volunteer map assigns numbered rule 77 to highway 11. Tim McNamara independently recorded the same path onset, period and displacement for RLRRLLR. [Langton’s Ant Project · rule 77, highway 11](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=77&fields=895) · [McNamara · rectangle certificate](https://github.com/timClicks/turmite-autoresearch/blob/a9dfa4db41fd804621538207b652c955bd8db982/experiments/archive/2026-10-highway-decider/results/decide_all.csv#L111)

**Drawing. Earlier footprint. Ordered traversal. Earlier traversal.** This drawing first appears on an atlas plate in v1.2.0 under LRLLRRL. McNamara published the same ordered turn cycle for the mirrored rule. [Published turn cycle](https://github.com/timClicks/turmite-autoresearch/blob/a9dfa4db41fd804621538207b652c955bd8db982/experiments/archive/2026-10-highway-preconditions/results/seeds.tsv#L17) · [Drawing representative LRLLRRL](../../rules/07/LRLLRRL.md) · [Ten drawings added in v1.2.0](../../catalogue/short-highways.md)

**Proof.** A replay of this literal word from blank certifies propagation at move 344,232. Reversing to the last failed comparisons gives the three onsets above. A second propagation check starts at the first full event. [One period of physical departures](../../data/traces/LRLLRRL.csv) · [Proof record](../../data/proof-records.json) · [Verification method](../../METHODS.md)

[Open this rule in the atlas](https://lcww1.github.io/turmite-highway-atlas/#LRLLRRL) · [Browse the catalogue](../../catalogue/)

<!-- claim-evidence -->
## Check the evidence

Find `LRLLRRL/highway`, `LRLLRRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLLRRL` in the evidence tables.

`python3 tools/evidence.py LRLLRRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLLRRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLLRRL 168 2 -2 192632
```
<!-- /claim-evidence -->
