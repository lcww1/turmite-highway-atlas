# LLRRRLLLLLRRR

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRRRLLLLLRRR) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/5240ebe0b9db1485e85e.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLRRRLLLLLRRR](../../images/LLRRRLLLLLRRR.png)

| Quantity | Value |
|---|---:|
| First repeating position | 534,311 |
| Position and incoming heading | 534,312 |
| Full read/write event | 534,313 |
| Least period | 192 |
| Displacement (east, north) | (+2, +2) |

**Previously reported.** Volunteer 7,196 is the literal spelling. All three dated maps assign it to highway 499. The atlas archived the physical trace in v1.21.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=7196&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L7197) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.21.0/data/thirteen/certificates.csv#L172)

**Drawing and traversal.** 38 edges per shortest spatial repeat. Tim McNamara’s published cycle for RRLLLRRRRR matches the drawing with a different order. [Comparison source](https://github.com/timClicks/turmite-autoresearch/blob/a9dfa4db41fd804621538207b652c955bd8db982/experiments/archive/2026-10-highway-preconditions/results/seeds.tsv#L148) [Evidence and scope](../../SOURCES.md#the-72-thirteen-letter-drawings)

The propagation check holds at move 590,016 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLRRRLLLLLRRR.csv) · [Onset window and numbered turns](../../data/thirteen/evidence.zip) · [Verification](../../METHODS.md#the-72-thirteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLRRRLLLLLRRR/highway`, `LLRRRLLLLLRRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRRRLLLLLRRR` in the evidence tables.

`python3 tools/evidence.py LLRRRLLLLLRRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRRRLLLLLRRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRRRLLLLLRRR 192 2 2 534313
```
<!-- /claim-evidence -->
