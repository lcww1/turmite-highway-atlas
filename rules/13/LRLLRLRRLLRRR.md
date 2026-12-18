# LRLLRLRRLLRRR

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLLRLRRLLRRR) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/9309dd79f2574aa8b1d7.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LRLLRLRRLLRRR](../../images/LRLLRLRRLLRRR.png)

| Quantity | Value |
|---|---:|
| First repeating position | 1,384 |
| Position and incoming heading | 1,385 |
| Full read/write event | 1,386 |
| Least period | 152 |
| Displacement (east, north) | (-2, +2) |

**Previously reported.** Volunteer 7,378 is the literal spelling. All three dated maps assign it to highway 275. The atlas archived the physical trace in v1.21.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=7378&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L7379) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.21.0/data/thirteen/certificates.csv#L114)

**Drawing and traversal.** 51 edges per shortest spatial repeat. Tim McNamara’s published cycle for RLRRLRLLRRLL matches the drawing and ordered cycle. [Comparison source](https://github.com/timClicks/turmite-autoresearch/blob/a9dfa4db41fd804621538207b652c955bd8db982/experiments/archive/2026-10-highway-preconditions/results/seeds.tsv#L331) [Evidence and scope](../../SOURCES.md#the-72-thirteen-letter-drawings)

The propagation check holds at move 2,584 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LRLLRLRRLLRRR.csv) · [Onset window and numbered turns](../../data/thirteen/evidence.zip) · [Verification](../../METHODS.md#the-72-thirteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LRLLRLRRLLRRR/highway`, `LRLLRLRRLLRRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLLRLRRLLRRR` in the evidence tables.

`python3 tools/evidence.py LRLLRLRRLLRRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLLRLRRLLRRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLLRLRRLLRRR 152 -2 2 1386
```
<!-- /claim-evidence -->
