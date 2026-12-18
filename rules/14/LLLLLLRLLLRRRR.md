# LLLLLLRLLLRRRR

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLLLLRLLLRRRR) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/7e02f819b4088c09764f.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLLLLLRLLLRRRR](../../images/LLLLLLRLLLRRRR.png)

| Quantity | Value |
|---|---:|
| First repeating position | 5,974,134 |
| Position and incoming heading | 5,974,135 |
| Full read/write event | 5,974,285 |
| Least period | 284 |
| Displacement (east, north) | (+2, -2) |

**Previously reported.** Volunteer 15,424 is the literal spelling. All three dated maps assign it to highway 939. The atlas archived the physical trace in v1.24.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=15424&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L15425) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.24.0/data/fourteen/certificates.csv#L466)

**Drawing and traversal.** 41 edges per shortest spatial repeat. Tim McNamara’s published cycle for RRRRRLRRRLRL matches the drawing with a different order. [Comparison source](https://github.com/timClicks/turmite-autoresearch/blob/a9dfa4db41fd804621538207b652c955bd8db982/experiments/archive/2026-10-highway-preconditions/results/seeds.tsv#L380) [Evidence and scope](../../SOURCES.md#the-111-fourteen-letter-drawings)

The propagation check holds at move 6,107,420 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLLLLLRLLLRRRR.csv) · [Onset window and numbered turns](../../data/fourteen/evidence.zip) · [Verification](../../METHODS.md#the-111-fourteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLLLLLRLLLRRRR/highway`, `LLLLLLRLLLRRRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLLLLRLLLRRRR` in the evidence tables.

`python3 tools/evidence.py LLLLLLRLLLRRRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLLLLRLLLRRRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLLLLRLLLRRRR 284 2 -2 5974285
```
<!-- /claim-evidence -->
