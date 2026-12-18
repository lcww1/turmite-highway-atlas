# LRLLLRLRRLLRLLL

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLLLRLRRLLRLLL) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/13498ff3f0059c8b7399.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LRLLLRLRRLLRLLL](../../images/LRLLLRLRRLLRLLL.png)

| Quantity | Value |
|---|---:|
| First repeating position | 52,856,626 |
| Position and incoming heading | 52,856,627 |
| Full read/write event | 52,856,628 |
| Least period | 244 |
| Displacement (east, north) | (-2, +2) |

**Previously reported.** Volunteer 30,301 is the whole-word mirror. All three dated maps assign it to highway 77. The atlas archived the physical trace in v1.27.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=30301&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L30302) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.27.0/data/fifteen/certificates.csv#L824)

**Drawing and traversal.** 64 edges per shortest spatial repeat. Tim McNamara’s published cycle for RLRRRLRLLR matches the drawing with a different order. [Comparison source](https://github.com/timClicks/turmite-autoresearch/blob/a9dfa4db41fd804621538207b652c955bd8db982/experiments/archive/2026-10-highway-preconditions/results/seeds.tsv#L111) [Evidence and scope](../../SOURCES.md#the-154-fifteen-letter-drawings)

The propagation check holds at move 52,969,716 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LRLLLRLRRLLRLLL.csv) · [Onset window and numbered turns](../../data/fifteen/evidence.zip) · [Verification](../../METHODS.md#the-154-fifteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LRLLLRLRRLLRLLL/highway`, `LRLLLRLRRLLRLLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLLLRLRRLLRLLL` in the evidence tables.

`python3 tools/evidence.py LRLLLRLRRLLRLLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLLLRLRRLLRLLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLLLRLRRLLRLLL 244 -2 2 52856628
```
<!-- /claim-evidence -->
