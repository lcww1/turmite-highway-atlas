# LLRLRRLLLLRLRR

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRLRRLLLLRLRR) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/504c147b42e021eb2288.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLRLRRLLLLRLRR](../../images/LLRLRRLLLLRLRR.png)

| Quantity | Value |
|---|---:|
| First repeating position | 9,374 |
| Position and incoming heading | 9,375 |
| Full read/write event | 9,518 |
| Least period | 264 |
| Displacement (east, north) | (+2, -2) |

**Previously reported.** Volunteer 13,364 is the literal spelling. All three dated maps assign it to highway 306. The atlas archived the physical trace in v1.24.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=13364&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L13365) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.24.0/data/fourteen/certificates.csv#L448)

**Drawing and traversal.** 76 edges per shortest spatial repeat. Tim McNamara’s published cycle for RRLRLLRRRLLL matches the drawing and ordered cycle. [Comparison source](https://github.com/timClicks/turmite-autoresearch/blob/a9dfa4db41fd804621538207b652c955bd8db982/experiments/archive/2026-10-highway-preconditions/results/seeds.tsv#L310) [Evidence and scope](../../SOURCES.md#the-111-fourteen-letter-drawings)

The propagation check holds at move 17,160 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLRLRRLLLLRLRR.csv) · [Onset window and numbered turns](../../data/fourteen/evidence.zip) · [Verification](../../METHODS.md#the-111-fourteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLRLRRLLLLRLRR/highway`, `LLRLRRLLLLRLRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRLRRLLLLRLRR` in the evidence tables.

`python3 tools/evidence.py LLRLRRLLLLRLRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRLRRLLLLRLRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRLRRLLLLRLRR 264 2 -2 9518
```
<!-- /claim-evidence -->
