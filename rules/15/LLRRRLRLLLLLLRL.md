# LLRRRLRLLLLLLRL

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRRRLRLLLLLLRL) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/0fc70178e695cd1570bf.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLRRRLRLLLLLLRL](../../images/LLRRRLRLLLLLLRL.png)

| Quantity | Value |
|---|---:|
| First repeating position | 7,538,782 |
| Position and incoming heading | 7,538,783 |
| Full read/write event | 7,538,787 |
| Least period | 436 |
| Displacement (east, north) | (+2, +2) |

**Previously reported.** Volunteer 24,483 is the whole-word mirror. All three dated maps assign it to highway 1331. The atlas archived the physical trace in v1.27.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=24483&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L24484) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.27.0/data/fifteen/certificates.csv#L1009)

**Drawing and traversal.** 48 edges per shortest spatial repeat. Tim McNamara’s published cycle for RRRRRRLLLR matches the drawing with a different order. [Comparison source](https://github.com/timClicks/turmite-autoresearch/blob/a9dfa4db41fd804621538207b652c955bd8db982/experiments/archive/2026-10-highway-preconditions/results/seeds.tsv#L564) [Evidence and scope](../../SOURCES.md#the-154-fifteen-letter-drawings)

The propagation check holds at move 7,590,324 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLRRRLRLLLLLLRL.csv) · [Onset window and numbered turns](../../data/fifteen/evidence.zip) · [Verification](../../METHODS.md#the-154-fifteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLRRRLRLLLLLLRL/highway`, `LLRRRLRLLLLLLRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRRRLRLLLLLLRL` in the evidence tables.

`python3 tools/evidence.py LLRRRLRLLLLLLRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRRRLRLLLLLLRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRRRLRLLLLLLRL 436 2 2 7538787
```
<!-- /claim-evidence -->
