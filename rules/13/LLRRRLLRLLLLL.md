# LLRRRLLRLLLLL

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRRRLLRLLLLL) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/6320b83f125f50946457.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLRRRLLRLLLLL](../../images/LLRRRLLRLLLLL.png)

| Quantity | Value |
|---|---:|
| First repeating position | 6,136,507 |
| Position and incoming heading | 6,136,508 |
| Full read/write event | 6,136,509 |
| Least period | 256 |
| Displacement (east, north) | (+2, +2) |

**Previously reported.** Volunteer 8,035 is the whole-word mirror. All three dated maps assign it to highway 556. The atlas archived the physical trace in v1.21.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=8035&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L8036) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.21.0/data/thirteen/certificates.csv#L223)

**Drawing and traversal.** 68 edges per shortest spatial repeat. Tim McNamara’s published cycle for RRLRLLRRRLL matches the drawing with a different order. [Comparison source](https://github.com/timClicks/turmite-autoresearch/blob/a9dfa4db41fd804621538207b652c955bd8db982/experiments/archive/2026-10-highway-preconditions/results/seeds.tsv#L167) [Evidence and scope](../../SOURCES.md#the-72-thirteen-letter-drawings)

The propagation check holds at move 6,291,712 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLRRRLLRLLLLL.csv) · [Onset window and numbered turns](../../data/thirteen/evidence.zip) · [Verification](../../METHODS.md#the-72-thirteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLRRRLLRLLLLL/highway`, `LLRRRLLRLLLLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRRRLLRLLLLL` in the evidence tables.

`python3 tools/evidence.py LLRRRLLRLLLLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRRRLLRLLLLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRRRLLRLLLLL 256 2 2 6136509
```
<!-- /claim-evidence -->
