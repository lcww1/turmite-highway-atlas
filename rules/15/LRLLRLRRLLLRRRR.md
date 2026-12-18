# LRLLRLRRLLLRRRR

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLLRLRRLLLRRRR) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/13498ff3f0059c8b7399.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LRLLRLRRLLLRRRR](../../images/LRLLRLRRLLLRRRR.png)

| Quantity | Value |
|---|---:|
| First repeating position | 5,136 |
| Position and incoming heading | 5,137 |
| Full read/write event | 5,137 |
| Least period | 200 |
| Displacement (east, north) | (-2, +2) |

**Previously reported.** Volunteer 30,930 is the literal spelling. All three dated maps assign it to highway 1614. The atlas archived the physical trace in v1.27.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=30930&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L30931) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.27.0/data/fifteen/certificates.csv#L656)

**Drawing and traversal.** 64 edges per shortest spatial repeat. Tim McNamara’s published cycle for RLRRRLRLLR matches the drawing with a different order. [Comparison source](https://github.com/timClicks/turmite-autoresearch/blob/a9dfa4db41fd804621538207b652c955bd8db982/experiments/archive/2026-10-highway-preconditions/results/seeds.tsv#L111) [Evidence and scope](../../SOURCES.md#the-154-fifteen-letter-drawings)

The propagation check holds at move 6,600 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LRLLRLRRLLLRRRR.csv) · [Onset window and numbered turns](../../data/fifteen/evidence.zip) · [Verification](../../METHODS.md#the-154-fifteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LRLLRLRRLLLRRRR/highway`, `LRLLRLRRLLLRRRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLLRLRRLLLRRRR` in the evidence tables.

`python3 tools/evidence.py LRLLRLRRLLLRRRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLLRLRRLLLRRRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLLRLRRLLLRRRR 200 -2 2 5137
```
<!-- /claim-evidence -->
