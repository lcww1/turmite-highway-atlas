# LRLRLRLRRLRLLL

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLRLRLRRLRLLL) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/2384711591cbaffc10c2.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LRLRLRLRRLRLLL](../../images/LRLRLRLRRLRLLL.png)

| Quantity | Value |
|---|---:|
| First repeating position | 13,618,827 |
| Position and incoming heading | 13,618,828 |
| Full read/write event | 13,618,828 |
| Least period | 1,132 |
| Displacement (east, north) | (+8, -12) |

**Previously reported.** Volunteer 14,933 is the whole-word mirror. All three dated maps assign it to highway 918. The atlas archived the physical trace in v1.24.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=14933&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L14934) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.24.0/data/fourteen/certificates.csv#L587)

**Drawing and traversal.** 455 edges per shortest spatial repeat. Tim McNamara’s published cycle for RLRLRLRLLRLL matches the drawing with a different order. [Comparison source](https://github.com/timClicks/turmite-autoresearch/blob/a9dfa4db41fd804621538207b652c955bd8db982/experiments/archive/2026-10-highway-preconditions/results/seeds.tsv#L322) [Evidence and scope](../../SOURCES.md#the-111-fourteen-letter-drawings)

The propagation check holds at move 13,621,310 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LRLRLRLRRLRLLL.csv) · [Onset window and numbered turns](../../data/fourteen/evidence.zip) · [Verification](../../METHODS.md#the-111-fourteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LRLRLRLRRLRLLL/highway`, `LRLRLRLRRLRLLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLRLRLRRLRLLL` in the evidence tables.

`python3 tools/evidence.py LRLRLRLRRLRLLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLRLRLRRLRLLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLRLRLRRLRLLL 1132 8 -12 13618828
```
<!-- /claim-evidence -->
