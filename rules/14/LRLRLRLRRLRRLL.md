# LRLRLRLRRLRRLL

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLRLRLRRLRRLL) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/2384711591cbaffc10c2.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LRLRLRLRRLRRLL](../../images/LRLRLRLRRLRRLL.png)

| Quantity | Value |
|---|---:|
| First repeating position | 485,528 |
| Position and incoming heading | 485,529 |
| Full read/write event | 485,529 |
| Least period | 1,128 |
| Displacement (east, north) | (-8, +12) |

**Previously reported.** Volunteer 12,885 is the whole-word mirror. All three dated maps assign it to highway 811. The atlas archived the physical trace in v1.24.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=12885&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L12886) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.24.0/data/fourteen/certificates.csv#L584)

**Drawing and traversal.** 455 edges per shortest spatial repeat. Tim McNamara’s published cycle for RLRLRLRLLRLL matches the drawing and ordered cycle. [Comparison source](https://github.com/timClicks/turmite-autoresearch/blob/a9dfa4db41fd804621538207b652c955bd8db982/experiments/archive/2026-10-highway-preconditions/results/seeds.tsv#L322) [Evidence and scope](../../SOURCES.md#the-111-fourteen-letter-drawings)

The propagation check holds at move 674,920 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LRLRLRLRRLRRLL.csv) · [Onset window and numbered turns](../../data/fourteen/evidence.zip) · [Verification](../../METHODS.md#the-111-fourteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LRLRLRLRRLRRLL/highway`, `LRLRLRLRRLRRLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLRLRLRRLRRLL` in the evidence tables.

`python3 tools/evidence.py LRLRLRLRRLRRLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLRLRLRRLRRLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLRLRLRRLRRLL 1128 -8 12 485529
```
<!-- /claim-evidence -->
