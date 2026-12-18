# LLLR

![Head path of LLLR over twelve periods and an enlargement of one period](../../images/LLLR.png)

| From the blank start | Physical moves |
|---|---:|
| First periodic position | 78 |
| First periodic position and incoming heading | 79 |
| First periodic position, heading and read/write event | 79 |
| Least period | 52 |

Every 52 moves the ant advances **(-2, -2)** in (east, north) coordinates. The plate begins at the first full event.

**Rule determination. Previously reported.** The volunteer database dates this record to 2019-04-21. The June 2023 volunteer map assigns numbered rule 8 to highway 4. Tim McNamara independently recorded the same path onset, period and displacement for RRRL. [Langton’s Ant Project · rule 8, highway 4](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=8&fields=895) · [McNamara · rectangle certificate](https://github.com/timClicks/turmite-autoresearch/blob/a9dfa4db41fd804621538207b652c955bd8db982/experiments/archive/2026-10-highway-decider/results/decide_all.csv#L21)

**Drawing. Earlier footprint. Ordered traversal. Earlier traversal.** Atlas v1.1.0 already illustrates this drawing under LLRLLR. McNamara published the same ordered turn cycle for the mirrored rule. [Published turn cycle](https://github.com/timClicks/turmite-autoresearch/blob/a9dfa4db41fd804621538207b652c955bd8db982/experiments/archive/2026-10-highway-preconditions/results/seeds.tsv#L4) · [Drawing representative LLRLLR](../../rules/06/LLRLLR.md) · [Ten drawings added in v1.2.0](../../catalogue/short-highways.md)

**Proof.** A replay of this literal word from blank certifies propagation at move 104. Reversing to the last failed comparisons gives the three onsets above. A second propagation check starts at the first full event. [One period of physical departures](../../data/traces/LLLR.csv) · [Proof record](../../data/proof-records.json) · [Verification method](../../METHODS.md)

[Open this rule in the atlas](https://lcww1.github.io/turmite-highway-atlas/#LLLR) · [Browse the catalogue](../../catalogue/)

<!-- claim-evidence -->
## Check the evidence

Find `LLLR/highway`, `LLLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLR` in the evidence tables.

`python3 tools/evidence.py LLLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLR 52 -2 -2 79
```
<!-- /claim-evidence -->
