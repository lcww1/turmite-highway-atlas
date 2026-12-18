# LLLLLLLRLLLLLRL

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLLLLLRLLLLLRL) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/67af554120e79af8ae53.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLLLLLLRLLLLLRL](../../images/LLLLLLLRLLLLLRL.png)

| Quantity | Value |
|---|---:|
| First repeating position | 19,738,731 |
| Position and incoming heading | 19,738,732 |
| Full read/write event | 19,738,736 |
| Least period | 590 |
| Displacement (east, north) | (+3, -3) |

**Previously reported.** Volunteer 24,447 is the whole-word mirror. All three dated maps assign it to highway 1335. The atlas archived the physical trace in v1.27.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=24447&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L24448) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.27.0/data/fifteen/certificates.csv#L1061)

**Drawing and traversal.** 64 edges per shortest spatial repeat. Tim McNamara’s published cycle for RRRRRRLLLRLL matches the drawing with a different order. [Comparison source](https://github.com/timClicks/turmite-autoresearch/blob/a9dfa4db41fd804621538207b652c955bd8db982/experiments/archive/2026-10-highway-preconditions/results/seeds.tsv#L320) [Evidence and scope](../../SOURCES.md#the-154-fifteen-letter-drawings)

The propagation check holds at move 19,937,854 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLLLLLLRLLLLLRL.csv) · [Onset window and numbered turns](../../data/fifteen/evidence.zip) · [Verification](../../METHODS.md#the-154-fifteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLLLLLLRLLLLLRL/highway`, `LLLLLLLRLLLLLRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLLLLLRLLLLLRL` in the evidence tables.

`python3 tools/evidence.py LLLLLLLRLLLLLRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLLLLLRLLLLLRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLLLLLRLLLLLRL 590 3 -3 19738736
```
<!-- /claim-evidence -->
