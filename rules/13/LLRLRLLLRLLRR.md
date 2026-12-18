# LLRLRLLLRLLRR

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRLRLLLRLLRR) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/5240ebe0b9db1485e85e.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLRLRLLLRLLRR](../../images/LLRLRLLLRLLRR.png)

| Quantity | Value |
|---|---:|
| First repeating position | 456 |
| Position and incoming heading | 457 |
| Full read/write event | 457 |
| Least period | 168 |
| Displacement (east, north) | (+2, +2) |

**Previously reported.** Volunteer 6,420 is the literal spelling. All three dated maps assign it to highway 459. The atlas archived the physical trace in v1.21.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=6420&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L6421) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.21.0/data/thirteen/certificates.csv#L135)

**Drawing and traversal.** 38 edges per shortest spatial repeat. Tim McNamara’s published cycle for RRLLLRRRRR matches the drawing with a different order. [Comparison source](https://github.com/timClicks/turmite-autoresearch/blob/a9dfa4db41fd804621538207b652c955bd8db982/experiments/archive/2026-10-highway-preconditions/results/seeds.tsv#L148) [Evidence and scope](../../SOURCES.md#the-72-thirteen-letter-drawings)

The propagation check holds at move 840 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLRLRLLLRLLRR.csv) · [Onset window and numbered turns](../../data/thirteen/evidence.zip) · [Verification](../../METHODS.md#the-72-thirteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLRLRLLLRLLRR/highway`, `LLRLRLLLRLLRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRLRLLLRLLRR` in the evidence tables.

`python3 tools/evidence.py LLRLRLLLRLLRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRLRLLLRLLRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRLRLLLRLLRR 168 2 2 457
```
<!-- /claim-evidence -->
