# LRLRRRRRLRRRR

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLRRRRRLRRRR) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/49a9de98a1ed50438c30.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LRLRRRRRLRRRR](../../images/LRLRRRRRLRRRR.png)

| Quantity | Value |
|---|---:|
| First repeating position | 700 |
| Position and incoming heading | 701 |
| Full read/write event | 869 |
| Least period | 164 |
| Displacement (east, north) | (+2, -2) |

**Previously reported.** Volunteer 7,930 is the literal spelling. All three dated maps assign it to highway 549. The atlas archived the physical trace in v1.21.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=7930&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L7931) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.21.0/data/thirteen/certificates.csv#L128)

**Drawing and traversal.** 42 edges per shortest spatial repeat. Tim McNamara’s published cycle for RLRLLLRLLRL matches the drawing with a different order. [Comparison source](https://github.com/timClicks/turmite-autoresearch/blob/a9dfa4db41fd804621538207b652c955bd8db982/experiments/archive/2026-10-highway-preconditions/results/seeds.tsv#L175) [Evidence and scope](../../SOURCES.md#the-72-thirteen-letter-drawings)

The propagation check holds at move 1,476 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LRLRRRRRLRRRR.csv) · [Onset window and numbered turns](../../data/thirteen/evidence.zip) · [Verification](../../METHODS.md#the-72-thirteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LRLRRRRRLRRRR/highway`, `LRLRRRRRLRRRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLRRRRRLRRRR` in the evidence tables.

`python3 tools/evidence.py LRLRRRRRLRRRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLRRRRRLRRRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLRRRRRLRRRR 164 2 -2 869
```
<!-- /claim-evidence -->
