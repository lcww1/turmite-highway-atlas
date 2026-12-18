# LRLLRRLLLRLRL

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLLRRLLLRLRL) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/c6346ddc290ab5b90deb.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LRLLRRLLLRLRL](../../images/LRLLRRLLLRLRL.png)

| Quantity | Value |
|---|---:|
| First repeating position | 21,142,142 |
| Position and incoming heading | 21,142,143 |
| Full read/write event | 21,142,143 |
| Least period | 176 |
| Displacement (east, north) | (-2, -2) |

**Previously reported.** Volunteer 5,581 is the whole-word mirror. All three dated maps assign it to highway 424. The atlas archived the physical trace in v1.21.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=5581&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L5582) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.21.0/data/thirteen/certificates.csv#L150)

**Drawing and traversal.** 50 edges per shortest spatial repeat. Tim McNamara’s published cycle for RLRRLLRRRL matches the drawing with a different order. [Comparison source](https://github.com/timClicks/turmite-autoresearch/blob/a9dfa4db41fd804621538207b652c955bd8db982/experiments/archive/2026-10-highway-preconditions/results/seeds.tsv#L97) [Evidence and scope](../../SOURCES.md#the-72-thirteen-letter-drawings)

The propagation check holds at move 21,266,608 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LRLLRRLLLRLRL.csv) · [Onset window and numbered turns](../../data/thirteen/evidence.zip) · [Verification](../../METHODS.md#the-72-thirteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LRLLRRLLLRLRL/highway`, `LRLLRRLLLRLRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLLRRLLLRLRL` in the evidence tables.

`python3 tools/evidence.py LRLLRRLLLRLRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLLRRLLLRLRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLLRRLLLRLRL 176 -2 -2 21142143
```
<!-- /claim-evidence -->
