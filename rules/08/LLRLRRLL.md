# LLRLRRLL

![Head path of LLRLRRLL over twelve periods and an enlargement of one period](../../images/LLRLRRLL.png)

| From the blank start | Physical moves |
|---|---:|
| First periodic position | 109,817 |
| First periodic position and incoming heading | 109,818 |
| First periodic position, heading and read/write event | 109,818 |
| Least period | 436 |

Every 436 moves the ant advances **(-2, +2)** in (east, north) coordinates. The plate begins at the first full event.

**Rule determination. Previously reported.** The volunteer database dates this record to 2019-04-19. The June 2023 volunteer map assigns numbered rule 203 to highway 26. Tim McNamara independently recorded the same path onset, period and displacement for RRLRLLRR. [Langton’s Ant Project · rule 203, highway 26](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=203&fields=895) · [McNamara · rectangle certificate](https://github.com/timClicks/turmite-autoresearch/blob/a9dfa4db41fd804621538207b652c955bd8db982/experiments/archive/2026-10-highway-decider/results/decide_all.csv#L231)

**Drawing. Earlier footprint. Ordered traversal. Earlier traversal.** This drawing first appears on an atlas plate in v1.2.0 under LLRLRRLL. McNamara published the same ordered turn cycle for the mirrored rule. [Published turn cycle](https://github.com/timClicks/turmite-autoresearch/blob/a9dfa4db41fd804621538207b652c955bd8db982/experiments/archive/2026-10-highway-preconditions/results/seeds.tsv#L34) · [Drawing representative LLRLRRLL](../../rules/08/LLRLRRLL.md) · [Ten drawings added in v1.2.0](../../catalogue/short-highways.md)

**Proof.** A replay of this literal word from blank certifies propagation at move 112,052. Reversing to the last failed comparisons gives the three onsets above. A second propagation check starts at the first full event. [One period of physical departures](../../data/traces/LLRLRRLL.csv) · [Proof record](../../data/proof-records.json) · [Verification method](../../METHODS.md)

[Open this rule in the atlas](https://lcww1.github.io/turmite-highway-atlas/#LLRLRRLL) · [Browse the catalogue](../../catalogue/)

<!-- claim-evidence -->
## Check the evidence

Find `LLRLRRLL/highway`, `LLRLRRLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRLRRLL` in the evidence tables.

`python3 tools/evidence.py LLRLRRLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRLRRLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRLRRLL 436 -2 2 109818
```
<!-- /claim-evidence -->
