# LLRRRLRRRRRLR

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRRRLRRRRRLR) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/e508ef3d79ac5617da84.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLRRRLRRRRRLR](../../images/LLRRRLRRRRRLR.png)

| Quantity | Value |
|---|---:|
| First repeating position | 1,493,669 |
| Position and incoming heading | 1,493,670 |
| Full read/write event | 1,493,670 |
| Least period | 216 |
| Displacement (east, north) | (+2, +2) |

**Previously reported.** Volunteer 6,108 is the literal spelling. All three dated maps assign it to highway 446. The atlas archived the physical trace in v1.21.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=6108&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L6109) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.21.0/data/thirteen/certificates.csv#L195)

**Drawing and traversal.** 36 edges per shortest spatial repeat. Tim McNamara’s published cycle for RRLLRLRRL matches the drawing with a different order. [Comparison source](https://github.com/timClicks/turmite-autoresearch/blob/a9dfa4db41fd804621538207b652c955bd8db982/experiments/archive/2026-10-highway-preconditions/results/seeds.tsv#L52) [Evidence and scope](../../SOURCES.md#the-72-thirteen-letter-drawings)

The propagation check holds at move 1,548,504 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLRRRLRRRRRLR.csv) · [Onset window and numbered turns](../../data/thirteen/evidence.zip) · [Verification](../../METHODS.md#the-72-thirteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLRRRLRRRRRLR/highway`, `LLRRRLRRRRRLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRRRLRRRRRLR` in the evidence tables.

`python3 tools/evidence.py LLRRRLRRRRRLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRRRLRRRRRLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRRRLRRRRRLR 216 2 2 1493670
```
<!-- /claim-evidence -->
