# LLLRRR

![Head path of LLLRRR over twelve periods and an enlargement of one period](../../images/LLLRRR.png)

| From the blank start | Physical moves |
|---|---:|
| First periodic position | 98 |
| First periodic position and incoming heading | 99 |
| First periodic position, heading and read/write event | 99 |
| Least period | 38 |

Every 38 moves the ant advances **(+1, +1)** in (east, north) coordinates. The plate begins at the first full event.

**Rule determination. Previously reported.** The volunteer database dates this record to 2019-04-19. The June 2023 volunteer map assigns numbered rule 56 to highway 8. Tim McNamara independently recorded the same path onset, period and displacement for RRRLLL. [Langton’s Ant Project · rule 56, highway 8](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=56&fields=895) · [McNamara · rectangle certificate](https://github.com/timClicks/turmite-autoresearch/blob/a9dfa4db41fd804621538207b652c955bd8db982/experiments/archive/2026-10-highway-decider/results/decide_all.csv#L39)

**Drawing. Earlier footprint. Ordered traversal. Earlier traversal.** Atlas v1.1.0 already illustrates this drawing under LLLRRRLLLR. McNamara published the same ordered turn cycle for the mirrored rule. [Published turn cycle](https://github.com/timClicks/turmite-autoresearch/blob/a9dfa4db41fd804621538207b652c955bd8db982/experiments/archive/2026-10-highway-preconditions/results/seeds.tsv#L7) · [Drawing representative LLLRRRLLLR](../../rules/10/LLLRRRLLLR.md) · [Ten drawings added in v1.2.0](../../catalogue/short-highways.md)

**Proof.** A replay of this literal word from blank certifies propagation at move 190. Reversing to the last failed comparisons gives the three onsets above. A second propagation check starts at the first full event. [One period of physical departures](../../data/traces/LLLRRR.csv) · [Proof record](../../data/proof-records.json) · [Verification method](../../METHODS.md)

[Open this rule in the atlas](https://lcww1.github.io/turmite-highway-atlas/#LLLRRR) · [Browse the catalogue](../../catalogue/)

<!-- claim-evidence -->
## Check the evidence

Find `LLLRRR/highway`, `LLLRRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLRRR` in the evidence tables.

`python3 tools/evidence.py LLLRRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLRRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLRRR 38 1 1 99
```
<!-- /claim-evidence -->
