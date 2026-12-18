# LLRRRLRLLRRLLLR

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRRRLRLLRRLLLR) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/7da61dfa0268df72206f.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLRRRLRLLRRLLLR](../../images/LLRRRLRLLRRLLLR.png)

| Quantity | Value |
|---|---:|
| First repeating position | 541 |
| Position and incoming heading | 542 |
| Full read/write event | 542 |
| Least period | 482 |
| Displacement (east, north) | (+7, +7) |

**Previously reported.** Volunteer 18,012 is the literal spelling. All three dated maps assign it to highway 1057. The atlas archived the physical trace in v1.27.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=18012&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L18013) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.27.0/data/fifteen/certificates.csv#L1028)

**Drawing and traversal.** 108 edges per shortest spatial repeat. Tim McNamara’s published cycle for RRLLLRLRRLL matches the drawing with a different order. [Comparison source](https://github.com/timClicks/turmite-autoresearch/blob/a9dfa4db41fd804621538207b652c955bd8db982/experiments/archive/2026-10-highway-preconditions/results/seeds.tsv#L165) [Evidence and scope](../../SOURCES.md#the-154-fifteen-letter-drawings)

The propagation check holds at move 1,446 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLRRRLRLLRRLLLR.csv) · [Onset window and numbered turns](../../data/fifteen/evidence.zip) · [Verification](../../METHODS.md#the-154-fifteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLRRRLRLLRRLLLR/highway`, `LLRRRLRLLRRLLLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRRRLRLLRRLLLR` in the evidence tables.

`python3 tools/evidence.py LLRRRLRLLRRLLLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRRRLRLLRRLLLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRRRLRLLRRLLLR 482 7 7 542
```
<!-- /claim-evidence -->
