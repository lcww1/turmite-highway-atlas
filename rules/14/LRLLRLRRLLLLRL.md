# LRLLRLRRLLLLRL

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLLRLRRLLLLRL) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/5eca50d1651232898b98.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LRLLRLRRLLLLRL](../../images/LRLLRLRRLLLLRL.png)

| Quantity | Value |
|---|---:|
| First repeating position | 5,331,552 |
| Position and incoming heading | 5,331,553 |
| Full read/write event | 5,331,553 |
| Least period | 260 |
| Displacement (east, north) | (+2, -2) |

**Previously reported.** Volunteer 12,077 is the whole-word mirror. All three dated maps assign it to highway 771. The atlas archived the physical trace in v1.24.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=12077&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L12078) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.24.0/data/fourteen/certificates.csv#L439)

**Drawing and traversal.** 65 edges per shortest spatial repeat. Tim McNamara’s published cycle for RLRRLRLLRRR matches the drawing with a different order. [Comparison source](https://github.com/timClicks/turmite-autoresearch/blob/a9dfa4db41fd804621538207b652c955bd8db982/experiments/archive/2026-10-highway-preconditions/results/seeds.tsv#L267) [Evidence and scope](../../SOURCES.md#the-111-fourteen-letter-drawings)

The propagation check holds at move 5,591,300 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LRLLRLRRLLLLRL.csv) · [Onset window and numbered turns](../../data/fourteen/evidence.zip) · [Verification](../../METHODS.md#the-111-fourteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LRLLRLRRLLLLRL/highway`, `LRLLRLRRLLLLRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLLRLRRLLLLRL` in the evidence tables.

`python3 tools/evidence.py LRLLRLRRLLLLRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLLRLRRLLLLRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLLRLRRLLLLRL 260 2 -2 5331553
```
<!-- /claim-evidence -->
