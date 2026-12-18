# LLRRRLRLLRLLLRR

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRRRLRLLRLLLRR) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/7b9de4614a9cd1749317.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLRRRLRLLRLLLRR](../../images/LLRRRLRLLRLLLRR.png)

| Quantity | Value |
|---|---:|
| First repeating position | 333 |
| Position and incoming heading | 334 |
| Full read/write event | 334 |
| Least period | 326 |
| Displacement (east, north) | (+7, -7) |

**Previously reported.** Volunteer 25,180 is the literal spelling. All three dated maps assign it to highway 1360. The atlas archived the physical trace in v1.27.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=25180&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L25181) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.27.0/data/fifteen/certificates.csv#L945)

**Drawing and traversal.** 104 edges per shortest spatial repeat. Tim McNamara’s published cycle for RRLLLRLRRLR matches the drawing with a different order. [Comparison source](https://github.com/timClicks/turmite-autoresearch/blob/a9dfa4db41fd804621538207b652c955bd8db982/experiments/archive/2026-10-highway-preconditions/results/seeds.tsv#L233) [Evidence and scope](../../SOURCES.md#the-154-fifteen-letter-drawings)

The propagation check holds at move 978 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLRRRLRLLRLLLRR.csv) · [Onset window and numbered turns](../../data/fifteen/evidence.zip) · [Verification](../../METHODS.md#the-154-fifteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLRRRLRLLRLLLRR/highway`, `LLRRRLRLLRLLLRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRRRLRLLRLLLRR` in the evidence tables.

`python3 tools/evidence.py LLRRRLRLLRLLLRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRRRLRLLRLLLRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRRRLRLLRLLLRR 326 7 -7 334
```
<!-- /claim-evidence -->
