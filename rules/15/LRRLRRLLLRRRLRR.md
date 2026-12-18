# LRRLRRLLLRRRLRR

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRRLRRLLLRRRLRR) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/8b7bece070c2d195417b.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LRRLRRLLLRRRLRR](../../images/LRRLRRLLLRRRLRR.png)

| Quantity | Value |
|---|---:|
| First repeating position | 4,569,100 |
| Position and incoming heading | 4,569,101 |
| Full read/write event | 4,569,157 |
| Least period | 84 |
| Displacement (east, north) | (-2, +0) |

**Previously reported.** Volunteer 28,214 is the literal spelling. All three dated maps assign it to highway 316. The atlas archived the physical trace in v1.27.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=28214&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L28215) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.27.0/data/fifteen/certificates.csv#L137)

**Drawing and traversal.** 9 edges per shortest spatial repeat. Tim McNamara’s published cycle for RLLRLLRRRLLL matches the drawing and ordered cycle. [Comparison source](https://github.com/timClicks/turmite-autoresearch/blob/a9dfa4db41fd804621538207b652c955bd8db982/experiments/archive/2026-10-highway-preconditions/results/seeds.tsv#L309) [Evidence and scope](../../SOURCES.md#the-154-fifteen-letter-drawings)

The propagation check holds at move 4,644,948 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LRRLRRLLLRRRLRR.csv) · [Onset window and numbered turns](../../data/fifteen/evidence.zip) · [Verification](../../METHODS.md#the-154-fifteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LRRLRRLLLRRRLRR/highway`, `LRRLRRLLLRRRLRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRRLRRLLLRRRLRR` in the evidence tables.

`python3 tools/evidence.py LRRLRRLLLRRRLRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRRLRRLLLRRRLRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRRLRRLLLRRRLRR 84 -2 0 4569157
```
<!-- /claim-evidence -->
