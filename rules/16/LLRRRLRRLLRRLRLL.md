# LLRRRLRRLLRRLRLL

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRRRLRRLLRRLRLL) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/6c5649ed7083f8e330aa.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLRRRLRRLLRRLRLL](../../images/LLRRRLRRLLRRLRLL.png)

| Quantity | Value |
|---|---:|
| First repeating position | 353,463 |
| Position and incoming heading | 353,464 |
| Full read/write event | 353,464 |
| Least period | 152 |
| Displacement (east, north) | (+2, +2) |

**Previously reported.** Volunteer 54,051 is the whole-word mirror. All three dated maps assign it to highway 147. The atlas archived the physical trace in v1.30.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=54051&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L54052) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.30.0/data/sixteen/certificates.csv#L866)

**Drawing and traversal.** 34 edges per shortest spatial repeat. Tim McNamara’s published cycle for RRRRLRLLRLRL matches the drawing with a different order. [Comparison source](https://github.com/timClicks/turmite-autoresearch/blob/a9dfa4db41fd804621538207b652c955bd8db982/experiments/archive/2026-10-highway-preconditions/results/seeds.tsv#L364) [Evidence and scope](../../SOURCES.md#the-224-sixteen-letter-drawings)

The propagation check holds at move 467,096 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLRRRLRRLLRRLRLL.csv) · [Onset window and numbered turns](../../data/sixteen/evidence.zip) · [Verification](../../METHODS.md#the-224-sixteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLRRRLRRLLRRLRLL/highway`, `LLRRRLRRLLRRLRLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRRRLRRLLRRLRLL` in the evidence tables.

`python3 tools/evidence.py LLRRRLRRLLRRLRLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRRRLRRLLRRLRLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRRRLRRLLRRLRLL 152 2 2 353464
```
<!-- /claim-evidence -->
