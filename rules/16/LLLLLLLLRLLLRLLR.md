# LLLLLLLLRLLLRLLR

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLLLLLLRLLLRLLR) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/e7ced1e70f656e78091d.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLLLLLLLRLLLRLLR](../../images/LLLLLLLLRLLLRLLR.png)

| Quantity | Value |
|---|---:|
| First repeating position | 1,266 |
| Position and incoming heading | 1,267 |
| Full read/write event | 1,644 |
| Least period | 380 |
| Displacement (east, north) | (-2, +2) |

**Previously reported.** Volunteer 37,120 is the literal spelling. All three dated maps assign it to highway 1852. The atlas archived the physical trace in v1.30.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=37120&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L37121) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.30.0/data/sixteen/certificates.csv#L1842)

**Drawing and traversal.** 38 edges per shortest spatial repeat. Tim McNamara’s published cycle for RRRRRRLRRLRL matches the drawing with a different order. [Comparison source](https://github.com/timClicks/turmite-autoresearch/blob/a9dfa4db41fd804621538207b652c955bd8db982/experiments/archive/2026-10-highway-preconditions/results/seeds.tsv#L374) [Evidence and scope](../../SOURCES.md#the-224-sixteen-letter-drawings)

The propagation check holds at move 1,900 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLLLLLLLRLLLRLLR.csv) · [Onset window and numbered turns](../../data/sixteen/evidence.zip) · [Verification](../../METHODS.md#the-224-sixteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLLLLLLLRLLLRLLR/highway`, `LLLLLLLLRLLLRLLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLLLLLLRLLLRLLR` in the evidence tables.

`python3 tools/evidence.py LLLLLLLLRLLLRLLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLLLLLLRLLLRLLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLLLLLLRLLLRLLR 380 -2 2 1644
```
<!-- /claim-evidence -->
