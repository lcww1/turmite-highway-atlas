# LLRRRLL

![Head path of LLRRRLL over twelve periods and an enlargement of one period](../../images/LLRRRLL.png)

| From the blank start | Physical moves |
|---|---:|
| First periodic position | 976 |
| First periodic position and incoming heading | 977 |
| First periodic position, heading and read/write event | 977 |
| Least period | 120 |

Every 120 moves the ant advances **(-2, -2)** in (east, north) coordinates. The plate begins at the first full event.

**Rule determination. Previously reported.** The volunteer database dates this record to 2019-07-14. The June 2023 volunteer map assigns numbered rule 99 to highway 15. Tim McNamara independently recorded the same path onset, period and displacement for RRLLLRR. [Langton’s Ant Project · rule 99, highway 15](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=99&fields=895) · [McNamara · rectangle certificate](https://github.com/timClicks/turmite-autoresearch/blob/a9dfa4db41fd804621538207b652c955bd8db982/experiments/archive/2026-10-highway-decider/results/decide_all.csv#L129)

**Drawing. Earlier footprint. Ordered traversal. Earlier traversal.** Atlas v1.1.0 already illustrates this drawing under LLRRRLLLLRRR. McNamara published the same ordered turn cycle for the mirrored rule. [Published turn cycle](https://github.com/timClicks/turmite-autoresearch/blob/a9dfa4db41fd804621538207b652c955bd8db982/experiments/archive/2026-10-highway-preconditions/results/seeds.tsv#L20) · [Drawing representative LLRRRLLLLRRR](../../rules/12/LLRRRLLLLRRR.md) · [Ten drawings added in v1.2.0](../../catalogue/short-highways.md)

**Proof.** A replay of this literal word from blank certifies propagation at move 2,040. Reversing to the last failed comparisons gives the three onsets above. A second propagation check starts at the first full event. [One period of physical departures](../../data/traces/LLRRRLL.csv) · [Proof record](../../data/proof-records.json) · [Verification method](../../METHODS.md)

[Open this rule in the atlas](https://lcww1.github.io/turmite-highway-atlas/#LLRRRLL) · [Browse the catalogue](../../catalogue/)

<!-- claim-evidence -->
## Check the evidence

Find `LLRRRLL/highway`, `LLRRRLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRRRLL` in the evidence tables.

`python3 tools/evidence.py LLRRRLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRRRLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRRRLL 120 -2 -2 977
```
<!-- /claim-evidence -->
