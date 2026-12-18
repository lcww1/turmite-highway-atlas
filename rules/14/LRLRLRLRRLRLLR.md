# LRLRLRLRRLRLLR

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLRLRLRRLRLLR) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/2384711591cbaffc10c2.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LRLRLRLRRLRLLR](../../images/LRLRLRLRRLRLLR.png)

| Quantity | Value |
|---|---:|
| First repeating position | 12,277,630 |
| Position and incoming heading | 12,277,631 |
| Full read/write event | 12,277,631 |
| Least period | 1,132 |
| Displacement (east, north) | (-12, -8) |

**Previously reported.** Volunteer 9,642 is the literal spelling. All three dated maps assign it to highway 638. The atlas archived the physical trace in v1.24.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=9642&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L9643) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.24.0/data/fourteen/certificates.csv#L586)

**Drawing and traversal.** 455 edges per shortest spatial repeat. Tim McNamara’s published cycle for RLRLRLRLLRLL matches the drawing with a different order. [Comparison source](https://github.com/timClicks/turmite-autoresearch/blob/a9dfa4db41fd804621538207b652c955bd8db982/experiments/archive/2026-10-highway-preconditions/results/seeds.tsv#L322) [Evidence and scope](../../SOURCES.md#the-111-fourteen-letter-drawings)

The propagation check holds at move 12,462,146 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LRLRLRLRRLRLLR.csv) · [Onset window and numbered turns](../../data/fourteen/evidence.zip) · [Verification](../../METHODS.md#the-111-fourteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LRLRLRLRRLRLLR/highway`, `LRLRLRLRRLRLLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLRLRLRRLRLLR` in the evidence tables.

`python3 tools/evidence.py LRLRLRLRRLRLLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLRLRLRRLRLLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLRLRLRRLRLLR 1132 -12 -8 12277631
```
<!-- /claim-evidence -->
