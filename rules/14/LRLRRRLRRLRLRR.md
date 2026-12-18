# LRLRRRLRRLRLRR

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLRRRLRRLRLRR) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/56f3ab1b3cf84501e626.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LRLRRRLRRLRLRR](../../images/LRLRRRLRRLRLRR.png)

| Quantity | Value |
|---|---:|
| First repeating position | 128,258 |
| Position and incoming heading | 128,259 |
| Full read/write event | 128,260 |
| Least period | 144 |
| Displacement (east, north) | (+2, +2) |

**Previously reported.** Volunteer 13,754 is the literal spelling. All three dated maps assign it to highway 854. The atlas archived the physical trace in v1.24.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=13754&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L13755) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.24.0/data/fourteen/certificates.csv#L213)

**Drawing and traversal.** 43 edges per shortest spatial repeat. Tim McNamara’s published cycle for RLRLLLRRRLLR matches the drawing with a different order. [Comparison source](https://github.com/timClicks/turmite-autoresearch/blob/a9dfa4db41fd804621538207b652c955bd8db982/experiments/archive/2026-10-highway-preconditions/results/seeds.tsv#L439) [Evidence and scope](../../SOURCES.md#the-111-fourteen-letter-drawings)

The propagation check holds at move 147,600 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LRLRRRLRRLRLRR.csv) · [Onset window and numbered turns](../../data/fourteen/evidence.zip) · [Verification](../../METHODS.md#the-111-fourteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LRLRRRLRRLRLRR/highway`, `LRLRRRLRRLRLRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLRRRLRRLRLRR` in the evidence tables.

`python3 tools/evidence.py LRLRRRLRRLRLRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLRRRLRRLRLRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLRRRLRRLRLRR 144 2 2 128260
```
<!-- /claim-evidence -->
