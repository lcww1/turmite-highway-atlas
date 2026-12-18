# LLRLRRLLLRLRR

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRLRRLLLRLRR) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/6320b83f125f50946457.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLRLRRLLLRLRR](../../images/LLRLRRLLLRLRR.png)

| Quantity | Value |
|---|---:|
| First repeating position | 3,241,967 |
| Position and incoming heading | 3,241,968 |
| Full read/write event | 3,242,097 |
| Least period | 232 |
| Displacement (east, north) | (-2, -2) |

**Previously reported.** Volunteer 6,708 is the literal spelling. All three dated maps assign it to highway 161. The atlas archived the physical trace in v1.21.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=6708&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L6709) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.21.0/data/thirteen/certificates.csv#L210)

**Drawing and traversal.** 68 edges per shortest spatial repeat. Tim McNamara’s published cycle for RRLRLLRRRLL matches the drawing with a different order. [Comparison source](https://github.com/timClicks/turmite-autoresearch/blob/a9dfa4db41fd804621538207b652c955bd8db982/experiments/archive/2026-10-highway-preconditions/results/seeds.tsv#L167) [Evidence and scope](../../SOURCES.md#the-72-thirteen-letter-drawings)

The propagation check holds at move 3,326,184 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLRLRRLLLRLRR.csv) · [Onset window and numbered turns](../../data/thirteen/evidence.zip) · [Verification](../../METHODS.md#the-72-thirteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLRLRRLLLRLRR/highway`, `LLRLRRLLLRLRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRLRRLLLRLRR` in the evidence tables.

`python3 tools/evidence.py LLRLRRLLLRLRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRLRRLLLRLRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRLRRLLLRLRR 232 -2 -2 3242097
```
<!-- /claim-evidence -->
