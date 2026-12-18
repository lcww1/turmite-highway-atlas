# LLLLLRRLLLRLL

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLLLRRLLLRLL) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/e508ef3d79ac5617da84.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLLLLRRLLLRLL](../../images/LLLLLRRLLLRLL.png)

| Quantity | Value |
|---|---:|
| First repeating position | 22,913,117 |
| Position and incoming heading | 22,913,118 |
| Full read/write event | 22,913,328 |
| Least period | 436 |
| Displacement (east, north) | (-2, +2) |

**Previously reported.** Volunteer 7,071 is the whole-word mirror. All three dated maps assign it to highway 508. The atlas archived the physical trace in v1.21.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=7071&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L7072) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.21.0/data/thirteen/certificates.csv#L267)

**Drawing and traversal.** 36 edges per shortest spatial repeat. Tim McNamara’s published cycle for RRLLRLRRL matches the drawing with a different order. [Comparison source](https://github.com/timClicks/turmite-autoresearch/blob/a9dfa4db41fd804621538207b652c955bd8db982/experiments/archive/2026-10-highway-preconditions/results/seeds.tsv#L52) [Evidence and scope](../../SOURCES.md#the-72-thirteen-letter-drawings)

The propagation check holds at move 23,216,564 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLLLLRRLLLRLL.csv) · [Onset window and numbered turns](../../data/thirteen/evidence.zip) · [Verification](../../METHODS.md#the-72-thirteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLLLLRRLLLRLL/highway`, `LLLLLRRLLLRLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLLLRRLLLRLL` in the evidence tables.

`python3 tools/evidence.py LLLLLRRLLLRLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLLLRRLLLRLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLLLRRLLLRLL 436 -2 2 22913328
```
<!-- /claim-evidence -->
