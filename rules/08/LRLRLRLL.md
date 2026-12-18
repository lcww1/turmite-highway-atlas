# LRLRLRLL

![Head path of LRLRLRLL over twelve periods and an enlargement of one period](../../images/LRLRLRLL.png)

| From the blank start | Physical moves |
|---|---:|
| First periodic position | 4,172 |
| First periodic position and incoming heading | 4,173 |
| First periodic position, heading and read/write event | 4,174 |
| Least period | 88 |

Every 88 moves the ant advances **(-2, -2)** in (east, north) coordinates. The plate begins at the first full event.

**Rule determination. Previously reported.** The volunteer database dates this record to 2019-04-19. The June 2023 volunteer map assigns numbered rule 213 to highway 25. Tim McNamara independently recorded the same path onset, period and displacement for RLRLRLRR. [Langton’s Ant Project · rule 213, highway 25](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=213&fields=895) · [McNamara · rectangle certificate](https://github.com/timClicks/turmite-autoresearch/blob/a9dfa4db41fd804621538207b652c955bd8db982/experiments/archive/2026-10-highway-decider/results/decide_all.csv#L237)

**Drawing. Earlier footprint. Ordered traversal. Earlier traversal.** Atlas v1.1.0 already illustrates this drawing under LRLRLRLLLRL. McNamara published the same ordered turn cycle for the mirrored rule. [Published turn cycle](https://github.com/timClicks/turmite-autoresearch/blob/a9dfa4db41fd804621538207b652c955bd8db982/experiments/archive/2026-10-highway-preconditions/results/seeds.tsv#L35) · [Drawing representative LRLRLRLLLRL](../../rules/11/LRLRLRLLLRL.md) · [Ten drawings added in v1.2.0](../../catalogue/short-highways.md)

**Proof.** A replay of this literal word from blank certifies propagation at move 5,720. Reversing to the last failed comparisons gives the three onsets above. A second propagation check starts at the first full event. [One period of physical departures](../../data/traces/LRLRLRLL.csv) · [Proof record](../../data/proof-records.json) · [Verification method](../../METHODS.md)

[Open this rule in the atlas](https://lcww1.github.io/turmite-highway-atlas/#LRLRLRLL) · [Browse the catalogue](../../catalogue/)

<!-- claim-evidence -->
## Check the evidence

Find `LRLRLRLL/highway`, `LRLRLRLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLRLRLL` in the evidence tables.

`python3 tools/evidence.py LRLRLRLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLRLRLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLRLRLL 88 -2 -2 4174
```
<!-- /claim-evidence -->
