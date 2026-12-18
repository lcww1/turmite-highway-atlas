# LLRLRRLLLRRLLL

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRLRRLLLRRLLL) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/c538872ead0e1168a9da.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLRLRRLLLRRLLL](../../images/LLRLRRLLLRRLLL.png)

| Quantity | Value |
|---|---:|
| First repeating position | 3,684 |
| Position and incoming heading | 3,685 |
| Full read/write event | 3,885 |
| Least period | 312 |
| Displacement (east, north) | (-2, -2) |

**Previously reported.** Volunteer 14,795 is the whole-word mirror. All three dated maps assign it to highway 907. The atlas archived the physical trace in v1.24.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=14795&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L14796) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.24.0/data/fourteen/certificates.csv#L485)

**Drawing and traversal.** 92 edges per shortest spatial repeat. Tim McNamara’s published cycle for RRLLLRRLRRRR matches the drawing with a different order. [Comparison source](https://github.com/timClicks/turmite-autoresearch/blob/a9dfa4db41fd804621538207b652c955bd8db982/experiments/archive/2026-10-highway-preconditions/results/seeds.tsv#L544) [Evidence and scope](../../SOURCES.md#the-111-fourteen-letter-drawings)

The propagation check holds at move 5,304 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLRLRRLLLRRLLL.csv) · [Onset window and numbered turns](../../data/fourteen/evidence.zip) · [Verification](../../METHODS.md#the-111-fourteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLRLRRLLLRRLLL/highway`, `LLRLRRLLLRRLLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRLRRLLLRRLLL` in the evidence tables.

`python3 tools/evidence.py LLRLRRLLLRRLLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRLRRLLLRRLLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRLRRLLLRRLLL 312 -2 -2 3885
```
<!-- /claim-evidence -->
