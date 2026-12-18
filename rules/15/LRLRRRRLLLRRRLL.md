# LRLRRRRLLLRRRLL

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLRRRRLLLRRRLL) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/b8d17d9fb3b0dd35c109.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LRLRRRRLLLRRRLL](../../images/LRLRRRRLLLRRRLL.png)

| Quantity | Value |
|---|---:|
| First repeating position | 616 |
| Position and incoming heading | 617 |
| Full read/write event | 780 |
| Least period | 168 |
| Displacement (east, north) | (-2, +2) |

**Previously reported.** Volunteer 25,477 is the whole-word mirror. All three dated maps assign it to highway 1374. The atlas archived the physical trace in v1.27.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=25477&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L25478) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.27.0/data/fifteen/certificates.csv#L505)

**Drawing and traversal.** 43 edges per shortest spatial repeat. Tim McNamara’s published cycle for RLRLLLRLL matches the drawing with a different order. [Comparison source](https://github.com/timClicks/turmite-autoresearch/blob/a9dfa4db41fd804621538207b652c955bd8db982/experiments/archive/2026-10-highway-preconditions/results/seeds.tsv#L41) [Evidence and scope](../../SOURCES.md#the-154-fifteen-letter-drawings)

The propagation check holds at move 840 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LRLRRRRLLLRRRLL.csv) · [Onset window and numbered turns](../../data/fifteen/evidence.zip) · [Verification](../../METHODS.md#the-154-fifteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LRLRRRRLLLRRRLL/highway`, `LRLRRRRLLLRRRLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLRRRRLLLRRRLL` in the evidence tables.

`python3 tools/evidence.py LRLRRRRLLLRRRLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLRRRRLLLRRRLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLRRRRLLLRRRLL 168 -2 2 780
```
<!-- /claim-evidence -->
