# LLRLRRLLLRRRR

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRLRRLLLRRRR) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/f5e05a5cca86295f3f8e.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLRLRRLLLRRRR](../../images/LLRLRRLLLRRRR.png)

| Quantity | Value |
|---|---:|
| First repeating position | 16,734 |
| Position and incoming heading | 16,735 |
| Full read/write event | 16,809 |
| Least period | 196 |
| Displacement (east, north) | (-2, -2) |

**Previously reported.** Volunteer 7,732 is the literal spelling. All three dated maps assign it to highway 198. The atlas archived the physical trace in v1.21.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=7732&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L7733) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.21.0/data/thirteen/certificates.csv#L184)

**Drawing and traversal.** 60 edges per shortest spatial repeat. Tim McNamara’s published cycle for RRLRLLRRRLRL matches the drawing and ordered cycle. [Comparison source](https://github.com/timClicks/turmite-autoresearch/blob/a9dfa4db41fd804621538207b652c955bd8db982/experiments/archive/2026-10-highway-preconditions/results/seeds.tsv#L376) [Evidence and scope](../../SOURCES.md#the-72-thirteen-letter-drawings)

The propagation check holds at move 25,284 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLRLRRLLLRRRR.csv) · [Onset window and numbered turns](../../data/thirteen/evidence.zip) · [Verification](../../METHODS.md#the-72-thirteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLRLRRLLLRRRR/highway`, `LLRLRRLLLRRRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRLRRLLLRRRR` in the evidence tables.

`python3 tools/evidence.py LLRLRRLLLRRRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRLRRLLLRRRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRLRRLLLRRRR 196 -2 -2 16809
```
<!-- /claim-evidence -->
