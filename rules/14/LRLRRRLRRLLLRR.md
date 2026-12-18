# LRLRRRLRRLLLRR

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLRRRLRRLLLRR) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/2fafcf7d25c49bc313be.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LRLRRRLRRLLLRR](../../images/LRLRRRLRRLLLRR.png)

| Quantity | Value |
|---|---:|
| First repeating position | 32,110 |
| Position and incoming heading | 32,111 |
| Full read/write event | 32,243 |
| Least period | 128 |
| Displacement (east, north) | (+2, -2) |

**Previously reported.** Volunteer 12,730 is the literal spelling. All three dated maps assign it to highway 800. The atlas archived the physical trace in v1.24.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=12730&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L12731) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.24.0/data/fourteen/certificates.csv#L185)

**Drawing and traversal.** 41 edges per shortest spatial repeat. Tim McNamara’s published cycle for RLRLLLLRLLR matches the drawing with a different order. [Comparison source](https://github.com/timClicks/turmite-autoresearch/blob/a9dfa4db41fd804621538207b652c955bd8db982/experiments/archive/2026-10-highway-preconditions/results/seeds.tsv#L213) [Evidence and scope](../../SOURCES.md#the-111-fourteen-letter-drawings)

The propagation check holds at move 32,896 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LRLRRRLRRLLLRR.csv) · [Onset window and numbered turns](../../data/fourteen/evidence.zip) · [Verification](../../METHODS.md#the-111-fourteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LRLRRRLRRLLLRR/highway`, `LRLRRRLRRLLLRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLRRRLRRLLLRR` in the evidence tables.

`python3 tools/evidence.py LRLRRRLRRLLLRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLRRRLRRLLLRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLRRRLRRLLLRR 128 2 -2 32243
```
<!-- /claim-evidence -->
