# LLRLRRLRLLLLRLL

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRLRRLRLLLLRLL) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/fefcd60995448b7a1d2a.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLRLRRLRLLLLRLL](../../images/LLRLRRLRLLLLRLL.png)

| Quantity | Value |
|---|---:|
| First repeating position | 4,316,462 |
| Position and incoming heading | 4,316,463 |
| Full read/write event | 4,316,467 |
| Least period | 272 |
| Displacement (east, north) | (-2, +2) |

**Previously reported.** Volunteer 28,491 is the whole-word mirror. All three dated maps assign it to highway 1502. The atlas archived the physical trace in v1.27.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=28491&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L28492) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.27.0/data/fifteen/certificates.csv#L884)

**Drawing and traversal.** 81 edges per shortest spatial repeat. Tim McNamara’s published cycle for RRRLRRLLRL matches the drawing with a different order. [Comparison source](https://github.com/timClicks/turmite-autoresearch/blob/a9dfa4db41fd804621538207b652c955bd8db982/experiments/archive/2026-10-highway-preconditions/results/seeds.tsv#L89) [Evidence and scope](../../SOURCES.md#the-154-fifteen-letter-drawings)

The propagation check holds at move 4,456,720 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLRLRRLRLLLLRLL.csv) · [Onset window and numbered turns](../../data/fifteen/evidence.zip) · [Verification](../../METHODS.md#the-154-fifteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLRLRRLRLLLLRLL/highway`, `LLRLRRLRLLLLRLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRLRRLRLLLLRLL` in the evidence tables.

`python3 tools/evidence.py LLRLRRLRLLLLRLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRLRRLRLLLLRLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRLRRLRLLLLRLL 272 -2 2 4316467
```
<!-- /claim-evidence -->
