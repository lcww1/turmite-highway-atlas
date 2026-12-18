# LLRRLRLLLLLRLLR

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRRLRLLLLLRLLR) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/1b47894a6694072d804e.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLRRLRLLLLLRLLR](../../images/LLRRLRLLLLLRLLR.png)

| Quantity | Value |
|---|---:|
| First repeating position | 1,686,022 |
| Position and incoming heading | 1,686,023 |
| Full read/write event | 1,686,122 |
| Least period | 580 |
| Displacement (east, north) | (-6, +6) |

**Previously reported.** Volunteer 18,476 is the literal spelling. All three dated maps assign it to highway 1075. The atlas archived the physical trace in v1.27.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=18476&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L18477) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.27.0/data/fifteen/certificates.csv#L1058)

**Drawing and traversal.** 52 edges per shortest spatial repeat. Tim McNamara’s published cycle for RRRLRLLRLL matches the drawing with a different order. [Comparison source](https://github.com/timClicks/turmite-autoresearch/blob/a9dfa4db41fd804621538207b652c955bd8db982/experiments/archive/2026-10-highway-preconditions/results/seeds.tsv#L80) [Evidence and scope](../../SOURCES.md#the-154-fifteen-letter-drawings)

The propagation check holds at move 1,881,324 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLRRLRLLLLLRLLR.csv) · [Onset window and numbered turns](../../data/fifteen/evidence.zip) · [Verification](../../METHODS.md#the-154-fifteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLRRLRLLLLLRLLR/highway`, `LLRRLRLLLLLRLLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRRLRLLLLLRLLR` in the evidence tables.

`python3 tools/evidence.py LLRRLRLLLLLRLLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRRLRLLLLLRLLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRRLRLLLLLRLLR 580 -6 6 1686122
```
<!-- /claim-evidence -->
