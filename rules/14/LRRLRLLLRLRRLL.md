# LRRLRLLLRLRRLL

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRRLRLLLRLRRLL) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/77cd7ff43710146b55a9.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LRRLRLLLRLRRLL](../../images/LRRLRLLLRLRRLL.png)

| Quantity | Value |
|---|---:|
| First repeating position | 39,031,464 |
| Position and incoming heading | 39,031,465 |
| Full read/write event | 39,031,480 |
| Least period | 574 |
| Displacement (east, north) | (-5, +5) |

**Previously reported.** Volunteer 13,033 is the whole-word mirror. All three dated maps assign it to highway 825. The atlas archived the physical trace in v1.24.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=13033&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L13034) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.24.0/data/fourteen/certificates.csv#L554)

**Drawing and traversal.** 180 edges per shortest spatial repeat. Tim McNamara’s published cycle for RLLRLRRRL matches the drawing with a different order. [Comparison source](https://github.com/timClicks/turmite-autoresearch/blob/a9dfa4db41fd804621538207b652c955bd8db982/experiments/archive/2026-10-highway-preconditions/results/seeds.tsv#L53) [Evidence and scope](../../SOURCES.md#the-111-fourteen-letter-drawings)

The propagation check holds at move 39,087,612 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LRRLRLLLRLRRLL.csv) · [Onset window and numbered turns](../../data/fourteen/evidence.zip) · [Verification](../../METHODS.md#the-111-fourteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LRRLRLLLRLRRLL/highway`, `LRRLRLLLRLRRLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRRLRLLLRLRRLL` in the evidence tables.

`python3 tools/evidence.py LRRLRLLLRLRRLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRRLRLLLRLRRLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRRLRLLLRLRRLL 574 -5 5 39031480
```
<!-- /claim-evidence -->
