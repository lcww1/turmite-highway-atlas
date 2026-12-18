# LLLLLRRLLRLLL

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLLLRRLLRLLL) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/adde39270902c70ad7ff.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLLLLRRLLRLLL](../../images/LLLLLRRLLRLLL.png)

| Quantity | Value |
|---|---:|
| First repeating position | 27,947 |
| Position and incoming heading | 27,948 |
| Full read/write event | 28,065 |
| Least period | 588 |
| Displacement (east, north) | (-2, -2) |

**Previously reported.** Volunteer 7,583 is the whole-word mirror. All three dated maps assign it to highway 519. The atlas archived the physical trace in v1.21.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=7583&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L7584) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.21.0/data/thirteen/certificates.csv#L275)

**Drawing and traversal.** 61 edges per shortest spatial repeat. Tim McNamara’s published cycle for RRLRRRLLLR matches the drawing with a different order. [Comparison source](https://github.com/timClicks/turmite-autoresearch/blob/a9dfa4db41fd804621538207b652c955bd8db982/experiments/archive/2026-10-highway-preconditions/results/seeds.tsv#L107) [Evidence and scope](../../SOURCES.md#the-72-thirteen-letter-drawings)

The propagation check holds at move 38,220 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLLLLRRLLRLLL.csv) · [Onset window and numbered turns](../../data/thirteen/evidence.zip) · [Verification](../../METHODS.md#the-72-thirteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLLLLRRLLRLLL/highway`, `LLLLLRRLLRLLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLLLRRLLRLLL` in the evidence tables.

`python3 tools/evidence.py LLLLLRRLLRLLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLLLRRLLRLLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLLLRRLLRLLL 588 -2 -2 28065
```
<!-- /claim-evidence -->
