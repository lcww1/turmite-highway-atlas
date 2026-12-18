# LLLRLRRRRLLRRL

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLRLRRRRLLRRL) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/7e02f819b4088c09764f.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLLRLRRRRLLRRL](../../images/LLLRLRRRRLLRRL.png)

| Quantity | Value |
|---|---:|
| First repeating position | 17,032,099 |
| Position and incoming heading | 17,032,100 |
| Full read/write event | 17,032,230 |
| Least period | 276 |
| Displacement (east, north) | (+2, -2) |

**Previously reported.** Volunteer 9,751 is the whole-word mirror. All three dated maps assign it to highway 648. The atlas archived the physical trace in v1.24.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=9751&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L9752) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.24.0/data/fourteen/certificates.csv#L456)

**Drawing and traversal.** 41 edges per shortest spatial repeat. Tim McNamara’s published cycle for RRRRRLRRRLRL matches the drawing with a different order. [Comparison source](https://github.com/timClicks/turmite-autoresearch/blob/a9dfa4db41fd804621538207b652c955bd8db982/experiments/archive/2026-10-highway-preconditions/results/seeds.tsv#L380) [Evidence and scope](../../SOURCES.md#the-111-fourteen-letter-drawings)

The propagation check holds at move 17,240,340 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLLRLRRRRLLRRL.csv) · [Onset window and numbered turns](../../data/fourteen/evidence.zip) · [Verification](../../METHODS.md#the-111-fourteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLLRLRRRRLLRRL/highway`, `LLLRLRRRRLLRRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLRLRRRRLLRRL` in the evidence tables.

`python3 tools/evidence.py LLLRLRRRRLLRRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLRLRRRRLLRRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLRLRRRRLLRRL 276 2 -2 17032230
```
<!-- /claim-evidence -->
