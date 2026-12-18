# LLLLLLRRLLRRLRL

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLLLLRRLLRRLRL) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/67af554120e79af8ae53.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLLLLLRRLLRRLRL](../../images/LLLLLLRRLLRRLRL.png)

| Quantity | Value |
|---|---:|
| First repeating position | 194,331 |
| Position and incoming heading | 194,332 |
| Full read/write event | 194,333 |
| Least period | 1,516 |
| Displacement (east, north) | (-6, -6) |

**Previously reported.** Volunteer 21,311 is the whole-word mirror. All three dated maps assign it to highway 1194. The atlas archived the physical trace in v1.27.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=21311&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L21312) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.27.0/data/fifteen/certificates.csv#L1138)

**Drawing and traversal.** 64 edges per shortest spatial repeat. Tim McNamara’s published cycle for RRRRRRLLLRLL matches the drawing with a different order. [Comparison source](https://github.com/timClicks/turmite-autoresearch/blob/a9dfa4db41fd804621538207b652c955bd8db982/experiments/archive/2026-10-highway-preconditions/results/seeds.tsv#L320) [Evidence and scope](../../SOURCES.md#the-154-fifteen-letter-drawings)

The propagation check holds at move 389,612 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLLLLLRRLLRRLRL.csv) · [Onset window and numbered turns](../../data/fifteen/evidence.zip) · [Verification](../../METHODS.md#the-154-fifteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLLLLLRRLLRRLRL/highway`, `LLLLLLRRLLRRLRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLLLLRRLLRRLRL` in the evidence tables.

`python3 tools/evidence.py LLLLLLRRLLRRLRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLLLLRRLLRRLRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLLLLRRLLRRLRL 1516 -6 -6 194333
```
<!-- /claim-evidence -->
