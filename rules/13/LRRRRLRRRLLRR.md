# LRRRRLRRRLLRR

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRRRRLRRRLLRR) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/de7311697a1301c4fb9a.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LRRRRLRRRLLRR](../../images/LRRRRLRRRLLRR.png)

| Quantity | Value |
|---|---:|
| First repeating position | 2,283,782 |
| Position and incoming heading | 2,283,783 |
| Full read/write event | 2,283,784 |
| Least period | 240 |
| Displacement (east, north) | (+2, -2) |

**Previously reported.** Volunteer 6,622 is the literal spelling. All three dated maps assign it to highway 472. The atlas archived the physical trace in v1.21.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=6622&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L6623) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.21.0/data/thirteen/certificates.csv#L214)

**Drawing and traversal.** 56 edges per shortest spatial repeat. Tim McNamara’s published cycle for RLLLLRLLLR matches the drawing with a different order. [Comparison source](https://github.com/timClicks/turmite-autoresearch/blob/a9dfa4db41fd804621538207b652c955bd8db982/experiments/archive/2026-10-highway-preconditions/results/seeds.tsv#L106) [Evidence and scope](../../SOURCES.md#the-72-thirteen-letter-drawings)

The propagation check holds at move 2,457,840 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LRRRRLRRRLLRR.csv) · [Onset window and numbered turns](../../data/thirteen/evidence.zip) · [Verification](../../METHODS.md#the-72-thirteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LRRRRLRRRLLRR/highway`, `LRRRRLRRRLLRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRRRRLRRRLLRR` in the evidence tables.

`python3 tools/evidence.py LRRRRLRRRLLRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRRRRLRRRLLRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRRRRLRRRLLRR 240 2 -2 2283784
```
<!-- /claim-evidence -->
