# LLRLRRLLLLRLR

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRLRRLLLLRLR) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/6320b83f125f50946457.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLRLRRLLLLRLR](../../images/LLRLRRLLLLRLR.png)

| Quantity | Value |
|---|---:|
| First repeating position | 21,399 |
| Position and incoming heading | 21,400 |
| Full read/write event | 21,491 |
| Least period | 232 |
| Displacement (east, north) | (-2, -2) |

**Previously reported.** Volunteer 5,172 is the literal spelling. All three dated maps assign it to highway 161. The atlas archived the physical trace in v1.21.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=5172&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L5173) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.21.0/data/thirteen/certificates.csv#L208)

**Drawing and traversal.** 68 edges per shortest spatial repeat. Tim McNamara’s published cycle for RRLRLLRRRLL matches the drawing with a different order. [Comparison source](https://github.com/timClicks/turmite-autoresearch/blob/a9dfa4db41fd804621538207b652c955bd8db982/experiments/archive/2026-10-highway-preconditions/results/seeds.tsv#L167) [Evidence and scope](../../SOURCES.md#the-72-thirteen-letter-drawings)

The propagation check holds at move 29,928 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLRLRRLLLLRLR.csv) · [Onset window and numbered turns](../../data/thirteen/evidence.zip) · [Verification](../../METHODS.md#the-72-thirteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLRLRRLLLLRLR/highway`, `LLRLRRLLLLRLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRLRRLLLLRLR` in the evidence tables.

`python3 tools/evidence.py LLRLRRLLLLRLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRLRRLLLLRLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRLRRLLLLRLR 232 -2 -2 21491
```
<!-- /claim-evidence -->
