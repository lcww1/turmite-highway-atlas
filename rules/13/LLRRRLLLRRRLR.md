# LLRRRLLLRRRLR

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRRRLLLRRRLR) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/5240ebe0b9db1485e85e.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLRRRLLLRRRLR](../../images/LLRRRLLLRRRLR.png)

| Quantity | Value |
|---|---:|
| First repeating position | 115,214 |
| Position and incoming heading | 115,215 |
| Full read/write event | 115,215 |
| Least period | 224 |
| Displacement (east, north) | (+2, -2) |

**Previously reported.** Volunteer 5,916 is the literal spelling. All three dated maps assign it to highway 432. The atlas archived the physical trace in v1.21.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=5916&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L5917) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.21.0/data/thirteen/certificates.csv#L202)

**Drawing and traversal.** 38 edges per shortest spatial repeat. Tim McNamara’s published cycle for RRLLLRRRRR matches the drawing with a different order. [Comparison source](https://github.com/timClicks/turmite-autoresearch/blob/a9dfa4db41fd804621538207b652c955bd8db982/experiments/archive/2026-10-highway-preconditions/results/seeds.tsv#L148) [Evidence and scope](../../SOURCES.md#the-72-thirteen-letter-drawings)

The propagation check holds at move 229,600 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLRRRLLLRRRLR.csv) · [Onset window and numbered turns](../../data/thirteen/evidence.zip) · [Verification](../../METHODS.md#the-72-thirteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLRRRLLLRRRLR/highway`, `LLRRRLLLRRRLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRRRLLLRRRLR` in the evidence tables.

`python3 tools/evidence.py LLRRRLLLRRRLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRRRLLLRRRLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRRRLLLRRRLR 224 2 -2 115215
```
<!-- /claim-evidence -->
