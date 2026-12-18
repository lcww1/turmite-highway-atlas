# LLRRRLLRLLLRR

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRRRLLRLLLRR) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/f5e05a5cca86295f3f8e.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLRRRLLRLLLRR](../../images/LLRRRLLRLLLRR.png)

| Quantity | Value |
|---|---:|
| First repeating position | 21,949,675 |
| Position and incoming heading | 21,949,676 |
| Full read/write event | 21,949,780 |
| Least period | 276 |
| Displacement (east, north) | (-2, +2) |

**Previously reported.** Volunteer 6,300 is the literal spelling. All three dated maps assign it to highway 463. The atlas archived the physical trace in v1.21.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=6300&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L6301) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.21.0/data/thirteen/certificates.csv#L231)

**Drawing and traversal.** 60 edges per shortest spatial repeat. Tim McNamara’s published cycle for RRLLLRRLRR matches the drawing with a different order. [Comparison source](https://github.com/timClicks/turmite-autoresearch/blob/a9dfa4db41fd804621538207b652c955bd8db982/experiments/archive/2026-10-highway-preconditions/results/seeds.tsv#L135) [Evidence and scope](../../SOURCES.md#the-72-thirteen-letter-drawings)

The propagation check holds at move 22,044,948 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLRRRLLRLLLRR.csv) · [Onset window and numbered turns](../../data/thirteen/evidence.zip) · [Verification](../../METHODS.md#the-72-thirteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLRRRLLRLLLRR/highway`, `LLRRRLLRLLLRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRRRLLRLLLRR` in the evidence tables.

`python3 tools/evidence.py LLRRRLLRLLLRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRRRLLRLLLRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRRRLLRLLLRR 276 -2 2 21949780
```
<!-- /claim-evidence -->
