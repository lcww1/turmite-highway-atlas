# LLLLLLR

![Head path of LLLLLLR over twelve periods and an enlargement of one period](../../images/LLLLLLR.png)

| From the blank start | Physical moves |
|---|---:|
| First periodic position | 150 |
| First periodic position and incoming heading | 151 |
| First periodic position, heading and read/write event | 151 |
| Least period | 100 |

Every 100 moves the ant advances **(-2, -2)** in (east, north) coordinates. The plate begins at the first full event.

**Rule determination. Previously reported.** The volunteer database dates this record to 2019-04-21. The June 2023 volunteer map assigns numbered rule 64 to highway 9. Tim McNamara independently recorded the same path onset, period and displacement for RRRRRRL. [Langton’s Ant Project · rule 64, highway 9](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=64&fields=895) · [McNamara · rectangle certificate](https://github.com/timClicks/turmite-autoresearch/blob/a9dfa4db41fd804621538207b652c955bd8db982/experiments/archive/2026-10-highway-decider/results/decide_all.csv#L93)

**Drawing. Earlier footprint. Ordered traversal. Earlier traversal.** Atlas v1.1.0 already illustrates this drawing under LLRLLR. McNamara published the same ordered turn cycle for the mirrored rule. [Published turn cycle](https://github.com/timClicks/turmite-autoresearch/blob/a9dfa4db41fd804621538207b652c955bd8db982/experiments/archive/2026-10-highway-preconditions/results/seeds.tsv#L14) · [Drawing representative LLRLLR](../../rules/06/LLRLLR.md) · [Ten drawings added in v1.2.0](../../catalogue/short-highways.md)

**Proof.** A replay of this literal word from blank certifies propagation at move 300. Reversing to the last failed comparisons gives the three onsets above. A second propagation check starts at the first full event. [One period of physical departures](../../data/traces/LLLLLLR.csv) · [Proof record](../../data/proof-records.json) · [Verification method](../../METHODS.md)

[Open this rule in the atlas](https://lcww1.github.io/turmite-highway-atlas/#LLLLLLR) · [Browse the catalogue](../../catalogue/)

<!-- claim-evidence -->
## Check the evidence

Find `LLLLLLR/highway`, `LLLLLLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLLLLR` in the evidence tables.

`python3 tools/evidence.py LLLLLLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLLLLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLLLLR 100 -2 -2 151
```
<!-- /claim-evidence -->
