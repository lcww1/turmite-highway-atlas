# LRLRRLRLRLLLR

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLRRLRLRLLLR) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/775a32a4e0ea5c0f05d7.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LRLRRLRLRLLLR](../../images/LRLRRLRLRLLLR.png)

| Quantity | Value |
|---|---:|
| First repeating position | 2,097,666 |
| Position and incoming heading | 2,097,667 |
| Full read/write event | 2,097,667 |
| Least period | 1,192 |
| Displacement (east, north) | (-10, -10) |

**Previously reported.** Volunteer 4,442 is the literal spelling. All three dated maps assign it to highway 353. The atlas archived the physical trace in v1.21.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=4442&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L4443) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.21.0/data/thirteen/certificates.csv#L294)

**Drawing and traversal.** 373 edges per shortest spatial repeat. Tim McNamara’s published cycle for RLRLLRLRLRR matches the drawing and ordered cycle. [Comparison source](https://github.com/timClicks/turmite-autoresearch/blob/a9dfa4db41fd804621538207b652c955bd8db982/experiments/archive/2026-10-highway-preconditions/results/seeds.tsv#L255) [Evidence and scope](../../SOURCES.md#the-72-thirteen-letter-drawings)

The propagation check holds at move 2,259,312 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LRLRRLRLRLLLR.csv) · [Onset window and numbered turns](../../data/thirteen/evidence.zip) · [Verification](../../METHODS.md#the-72-thirteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LRLRRLRLRLLLR/highway`, `LRLRRLRLRLLLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLRRLRLRLLLR` in the evidence tables.

`python3 tools/evidence.py LRLRRLRLRLLLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLRRLRLRLLLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLRRLRLRLLLR 1192 -10 -10 2097667
```
<!-- /claim-evidence -->
