# LLRLRRLLLLLRR

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRLRRLLLLLRR) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/6be1ca37a72058443381.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLRLRRLLLLLRR](../../images/LLRLRRLLLLLRR.png)

| Quantity | Value |
|---|---:|
| First repeating position | 56,608 |
| Position and incoming heading | 56,609 |
| Full read/write event | 56,708 |
| Least period | 168 |
| Displacement (east, north) | (-2, +2) |

**Previously reported.** Volunteer 6,196 is the literal spelling. All three dated maps assign it to highway 118. The atlas archived the physical trace in v1.21.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=6196&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L6197) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.21.0/data/thirteen/certificates.csv#L134)

**Drawing and traversal.** 52 edges per shortest spatial repeat. Tim McNamara’s published cycle for RRLRLLRRRRL matches the drawing and ordered cycle. [Comparison source](https://github.com/timClicks/turmite-autoresearch/blob/a9dfa4db41fd804621538207b652c955bd8db982/experiments/archive/2026-10-highway-preconditions/results/seeds.tsv#L202) [Evidence and scope](../../SOURCES.md#the-72-thirteen-letter-drawings)

The propagation check holds at move 86,184 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLRLRRLLLLLRR.csv) · [Onset window and numbered turns](../../data/thirteen/evidence.zip) · [Verification](../../METHODS.md#the-72-thirteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLRLRRLLLLLRR/highway`, `LLRLRRLLLLLRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRLRRLLLLLRR` in the evidence tables.

`python3 tools/evidence.py LLRLRRLLLLLRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRLRRLLLLLRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRLRRLLLLLRR 168 -2 2 56708
```
<!-- /claim-evidence -->
