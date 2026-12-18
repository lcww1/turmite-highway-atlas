# LLLRLLRLLRLLL

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLRLLRLLRLLL) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/1ef8888087cea4b6faf1.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLLRLLRLLRLLL](../../images/LLLRLLRLLRLLL.png)

| Quantity | Value |
|---|---:|
| First repeating position | 473,210 |
| Position and incoming heading | 473,211 |
| Full read/write event | 473,211 |
| Least period | 212 |
| Displacement (east, north) | (-2, +2) |

**Previously reported.** Volunteer 7,607 is the whole-word mirror. All three dated maps assign it to highway 292. The atlas archived the physical trace in v1.21.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=7607&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L7608) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.21.0/data/thirteen/certificates.csv#L194)

**Drawing and traversal.** 41 edges per shortest spatial repeat. Tim McNamara’s published cycle for RRRLRRLRRLRR matches the drawing with a different order. [Comparison source](https://github.com/timClicks/turmite-autoresearch/blob/a9dfa4db41fd804621538207b652c955bd8db982/experiments/archive/2026-10-highway-preconditions/results/seeds.tsv#L503) [Evidence and scope](../../SOURCES.md#the-72-thirteen-letter-drawings)

The propagation check holds at move 651,476 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLLRLLRLLRLLL.csv) · [Onset window and numbered turns](../../data/thirteen/evidence.zip) · [Verification](../../METHODS.md#the-72-thirteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLLRLLRLLRLLL/highway`, `LLLRLLRLLRLLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLRLLRLLRLLL` in the evidence tables.

`python3 tools/evidence.py LLLRLLRLLRLLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLRLLRLLRLLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLRLLRLLRLLL 212 -2 2 473211
```
<!-- /claim-evidence -->
