# LLRL

![Head path of LLRL over twelve periods and an enlargement of one period](../../images/LLRL.png)

| From the blank start | Physical moves |
|---|---:|
| First periodic position | 256,240 |
| First periodic position and incoming heading | 256,241 |
| First periodic position, heading and read/write event | 256,241 |
| Least period | 384 |

Every 384 moves the ant advances **(+4, +4)** in (east, north) coordinates. The plate begins at the first full event.

**Rule determination. Previously reported.** The volunteer database dates this record to 2019-04-19. The June 2023 volunteer map assigns numbered rule 11 to highway 6. Tim McNamara independently recorded the same path onset, period and displacement for RRLR. [Langton’s Ant Project · rule 11, highway 6](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=11&fields=895) · [McNamara · rectangle certificate](https://github.com/timClicks/turmite-autoresearch/blob/a9dfa4db41fd804621538207b652c955bd8db982/experiments/archive/2026-10-highway-decider/results/decide_all.csv#L27)

**Drawing. Earlier footprint. Ordered traversal. Earlier traversal.** Atlas v1.1.0 already illustrates this drawing under LLRLLLRL. McNamara published the same ordered turn cycle for the mirrored rule. [Published turn cycle](https://github.com/timClicks/turmite-autoresearch/blob/a9dfa4db41fd804621538207b652c955bd8db982/experiments/archive/2026-10-highway-preconditions/results/seeds.tsv#L5) · [Drawing representative LLRLLLRL](../../rules/08/LLRLLLRL.md) · [Ten drawings added in v1.2.0](../../catalogue/short-highways.md)

**Proof.** A replay of this literal word from blank certifies propagation at move 393,600. Reversing to the last failed comparisons gives the three onsets above. A second propagation check starts at the first full event. [One period of physical departures](../../data/traces/LLRL.csv) · [Proof record](../../data/proof-records.json) · [Verification method](../../METHODS.md)

[Open this rule in the atlas](https://lcww1.github.io/turmite-highway-atlas/#LLRL) · [Browse the catalogue](../../catalogue/)

<!-- claim-evidence -->
## Check the evidence

Find `LLRL/highway`, `LLRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRL` in the evidence tables.

`python3 tools/evidence.py LLRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRL 384 4 4 256241
```
<!-- /claim-evidence -->
