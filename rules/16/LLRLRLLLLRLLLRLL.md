# LLRLRLLLLRLLLRLL

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRLRLLLLRLLLRLL) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/8ce4be93f7a584662758.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLRLRLLLLRLLLRLL](../../images/LLRLRLLLLRLLLRLL.png)

| Quantity | Value |
|---|---:|
| First repeating position | 33,746,271 |
| Position and incoming heading | 33,746,272 |
| Full read/write event | 33,746,272 |
| Least period | 404 |
| Displacement (east, north) | (-2, +2) |

**Previously reported.** Volunteer 56,811 is the whole-word mirror. All three dated maps assign it to highway 1361. The atlas archived the physical trace in v1.30.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=56811&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L56812) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.30.0/data/sixteen/certificates.csv#L1876)

**Drawing and traversal.** 94 edges per shortest spatial repeat. Tim McNamara’s published cycle for RRLLLRRRRLL matches the drawing with a different order. [Comparison source](https://github.com/timClicks/turmite-autoresearch/blob/a9dfa4db41fd804621538207b652c955bd8db982/experiments/archive/2026-10-highway-preconditions/results/seeds.tsv#L171) [Evidence and scope](../../SOURCES.md#the-224-sixteen-letter-drawings)

The propagation check holds at move 33,923,476 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLRLRLLLLRLLLRLL.csv) · [Onset window and numbered turns](../../data/sixteen/evidence.zip) · [Verification](../../METHODS.md#the-224-sixteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLRLRLLLLRLLLRLL/highway`, `LLRLRLLLLRLLLRLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRLRLLLLRLLLRLL` in the evidence tables.

`python3 tools/evidence.py LLRLRLLLLRLLLRLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRLRLLLLRLLLRLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRLRLLLLRLLLRLL 404 -2 2 33746272
```
<!-- /claim-evidence -->
