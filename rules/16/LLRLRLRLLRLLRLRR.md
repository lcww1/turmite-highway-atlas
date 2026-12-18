# LLRLRLRLLRLLRLRR

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRLRLRLLRLLRLRR) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/6c5649ed7083f8e330aa.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLRLRLRLLRLLRLRR](../../images/LLRLRLRLLRLLRLRR.png)

| Quantity | Value |
|---|---:|
| First repeating position | 80,439,956 |
| Position and incoming heading | 80,439,957 |
| Full read/write event | 80,439,961 |
| Least period | 168 |
| Displacement (east, north) | (-2, -2) |

**Previously reported.** Volunteer 53,844 is the literal spelling. All three dated maps assign it to highway 2398. The atlas archived the physical trace in v1.30.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=53844&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L53845) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.30.0/data/sixteen/certificates.csv#L992)

**Drawing and traversal.** 34 edges per shortest spatial repeat. Tim McNamara’s published cycle for RRRRLRLLRLRL matches the drawing with a different order. [Comparison source](https://github.com/timClicks/turmite-autoresearch/blob/a9dfa4db41fd804621538207b652c955bd8db982/experiments/archive/2026-10-highway-preconditions/results/seeds.tsv#L364) [Evidence and scope](../../SOURCES.md#the-224-sixteen-letter-drawings)

The propagation check holds at move 80,511,144 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLRLRLRLLRLLRLRR.csv) · [Onset window and numbered turns](../../data/sixteen/evidence.zip) · [Verification](../../METHODS.md#the-224-sixteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLRLRLRLLRLLRLRR/highway`, `LLRLRLRLLRLLRLRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRLRLRLLRLLRLRR` in the evidence tables.

`python3 tools/evidence.py LLRLRLRLLRLLRLRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRLRLRLLRLLRLRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRLRLRLLRLLRLRR 168 -2 -2 80439961
```
<!-- /claim-evidence -->
