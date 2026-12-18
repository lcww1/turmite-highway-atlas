# LLLLLRLLLRRLR

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLLLRLLLRRLR) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/e508ef3d79ac5617da84.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLLLLRLLLRRLR](../../images/LLLLLRLLLRRLR.png)

| Quantity | Value |
|---|---:|
| First repeating position | 89,413 |
| Position and incoming heading | 89,414 |
| Full read/write event | 89,622 |
| Least period | 240 |
| Displacement (east, north) | (-2, +2) |

**Previously reported.** Volunteer 5,664 is the literal spelling. All three dated maps assign it to highway 421. The atlas archived the physical trace in v1.21.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=5664&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L5665) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.21.0/data/thirteen/certificates.csv#L213)

**Drawing and traversal.** 36 edges per shortest spatial repeat. Tim McNamara’s published cycle for RRLLRLRRL matches the drawing with a different order. [Comparison source](https://github.com/timClicks/turmite-autoresearch/blob/a9dfa4db41fd804621538207b652c955bd8db982/experiments/archive/2026-10-highway-preconditions/results/seeds.tsv#L52) [Evidence and scope](../../SOURCES.md#the-72-thirteen-letter-drawings)

The propagation check holds at move 123,120 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLLLLRLLLRRLR.csv) · [Onset window and numbered turns](../../data/thirteen/evidence.zip) · [Verification](../../METHODS.md#the-72-thirteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLLLLRLLLRRLR/highway`, `LLLLLRLLLRRLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLLLRLLLRRLR` in the evidence tables.

`python3 tools/evidence.py LLLLLRLLLRRLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLLLRLLLRRLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLLLRLLLRRLR 240 -2 2 89622
```
<!-- /claim-evidence -->
