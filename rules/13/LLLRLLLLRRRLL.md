# LLLRLLLLRRRLL

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLRLLLLRRRLL) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/b61b731e90723e6bbbc1.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLLRLLLLRRRLL](../../images/LLLRLLLLRRRLL.png)

| Quantity | Value |
|---|---:|
| First repeating position | 1,357,166 |
| Position and incoming heading | 1,357,167 |
| Full read/write event | 1,357,168 |
| Least period | 336 |
| Displacement (east, north) | (-2, +2) |

**Previously reported.** Volunteer 6,391 is the whole-word mirror. All three dated maps assign it to highway 213. The atlas archived the physical trace in v1.21.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=6391&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L6392) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.21.0/data/thirteen/certificates.csv#L246)

**Drawing and traversal.** 69 edges per shortest spatial repeat. Tim McNamara’s published cycle for RRRLRRRRLLLR matches the drawing and ordered cycle. [Comparison source](https://github.com/timClicks/turmite-autoresearch/blob/a9dfa4db41fd804621538207b652c955bd8db982/experiments/archive/2026-10-highway-preconditions/results/seeds.tsv#L426) [Evidence and scope](../../SOURCES.md#the-72-thirteen-letter-drawings)

The propagation check holds at move 1,376,592 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLLRLLLLRRRLL.csv) · [Onset window and numbered turns](../../data/thirteen/evidence.zip) · [Verification](../../METHODS.md#the-72-thirteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLLRLLLLRRRLL/highway`, `LLLRLLLLRRRLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLRLLLLRRRLL` in the evidence tables.

`python3 tools/evidence.py LLLRLLLLRRRLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLRLLLLRRRLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLRLLLLRRRLL 336 -2 2 1357168
```
<!-- /claim-evidence -->
