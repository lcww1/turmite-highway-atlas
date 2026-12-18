# LLRLRRLLLRRLL

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRLRRLLLRRLL) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/6a3f6d53639352e0daad.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLRLRRLLLRRLL](../../images/LLRLRRLLLRRLL.png)

| Quantity | Value |
|---|---:|
| First repeating position | 13,288 |
| Position and incoming heading | 13,289 |
| Full read/write event | 13,427 |
| Least period | 360 |
| Displacement (east, north) | (+2, +2) |

**Previously reported.** Volunteer 6,603 is the whole-word mirror. All three dated maps assign it to highway 298. The atlas archived the physical trace in v1.21.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=6603&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L6604) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.21.0/data/thirteen/certificates.csv#L252)

**Drawing and traversal.** 100 edges per shortest spatial repeat. Tim McNamara’s published cycle for RRLRLLRRRLRR matches the drawing with a different order. [Comparison source](https://github.com/timClicks/turmite-autoresearch/blob/a9dfa4db41fd804621538207b652c955bd8db982/experiments/archive/2026-10-highway-preconditions/results/seeds.tsv#L505) [Evidence and scope](../../SOURCES.md#the-72-thirteen-letter-drawings)

The propagation check holds at move 23,400 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLRLRRLLLRRLL.csv) · [Onset window and numbered turns](../../data/thirteen/evidence.zip) · [Verification](../../METHODS.md#the-72-thirteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLRLRRLLLRRLL/highway`, `LLRLRRLLLRRLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRLRRLLLRRLL` in the evidence tables.

`python3 tools/evidence.py LLRLRRLLLRRLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRLRRLLLRRLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRLRRLLLRRLL 360 2 2 13427
```
<!-- /claim-evidence -->
