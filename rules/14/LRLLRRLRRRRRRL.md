# LRLLRRLRRRRRRL

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLLRRLRRRRRRL) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/82fe3b7963e03c0e078e.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LRLLRRLRRRRRRL](../../images/LRLLRRLRRRRRRL.png)

| Quantity | Value |
|---|---:|
| First repeating position | 31,964,156 |
| Position and incoming heading | 31,964,157 |
| Full read/write event | 31,964,158 |
| Least period | 732 |
| Displacement (east, north) | (-2, +6) |

**Previously reported.** Volunteer 8,269 is the whole-word mirror. All three dated maps assign it to highway 572. The atlas archived the physical trace in v1.24.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=8269&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L8270) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.24.0/data/fourteen/certificates.csv#L565)

**Drawing and traversal.** 201 edges per shortest spatial repeat. Tim McNamara’s published cycle for RLRRLLRLLLLL matches the drawing and ordered cycle. [Comparison source](https://github.com/timClicks/turmite-autoresearch/blob/a9dfa4db41fd804621538207b652c955bd8db982/experiments/archive/2026-10-highway-preconditions/results/seeds.tsv#L287) [Evidence and scope](../../SOURCES.md#the-111-fourteen-letter-drawings)

The propagation check holds at move 32,107,228 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LRLLRRLRRRRRRL.csv) · [Onset window and numbered turns](../../data/fourteen/evidence.zip) · [Verification](../../METHODS.md#the-111-fourteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LRLLRRLRRRRRRL/highway`, `LRLLRRLRRRRRRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLLRRLRRRRRRL` in the evidence tables.

`python3 tools/evidence.py LRLLRRLRRRRRRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLLRRLRRRRRRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLLRRLRRRRRRL 732 -2 6 31964158
```
<!-- /claim-evidence -->
