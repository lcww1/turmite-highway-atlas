# LRLRLRRLRRRRR

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLRLRRLRRRRR) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/fc05739f38e86e1187fe.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LRLRLRRLRRRRR](../../images/LRLRLRRLRRRRR.png)

| Quantity | Value |
|---|---:|
| First repeating position | 120,293 |
| Position and incoming heading | 120,294 |
| Full read/write event | 120,470 |
| Least period | 180 |
| Displacement (east, north) | (-2, -2) |

**Previously reported.** Volunteer 8,042 is the literal spelling. All three dated maps assign it to highway 327. The atlas archived the physical trace in v1.21.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=8042&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L8043) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.21.0/data/thirteen/certificates.csv#L157)

**Drawing and traversal.** 51 edges per shortest spatial repeat. Tim McNamara’s published cycle for RLRLRLLRLLL matches the drawing with a different order. [Comparison source](https://github.com/timClicks/turmite-autoresearch/blob/a9dfa4db41fd804621538207b652c955bd8db982/experiments/archive/2026-10-highway-preconditions/results/seeds.tsv#L153) [Evidence and scope](../../SOURCES.md#the-72-thirteen-letter-drawings)

The propagation check holds at move 184,500 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LRLRLRRLRRRRR.csv) · [Onset window and numbered turns](../../data/thirteen/evidence.zip) · [Verification](../../METHODS.md#the-72-thirteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LRLRLRRLRRRRR/highway`, `LRLRLRRLRRRRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLRLRRLRRRRR` in the evidence tables.

`python3 tools/evidence.py LRLRLRRLRRRRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLRLRRLRRRRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLRLRRLRRRRR 180 -2 -2 120470
```
<!-- /claim-evidence -->
