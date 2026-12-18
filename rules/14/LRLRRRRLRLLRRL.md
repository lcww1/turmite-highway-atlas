# LRLRRRRLRLLRRL

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLRRRRLRLLRRL) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/2fafcf7d25c49bc313be.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LRLRRRRLRLLRRL](../../images/LRLRRRRLRLLRRL.png)

| Quantity | Value |
|---|---:|
| First repeating position | 292,995 |
| Position and incoming heading | 292,996 |
| Full read/write event | 293,150 |
| Least period | 156 |
| Displacement (east, north) | (-2, -2) |

**Previously reported.** Volunteer 9,861 is the whole-word mirror. All three dated maps assign it to highway 652. The atlas archived the physical trace in v1.24.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=9861&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L9862) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.24.0/data/fourteen/certificates.csv#L240)

**Drawing and traversal.** 41 edges per shortest spatial repeat. Tim McNamara’s published cycle for RLRLLLLRLLR matches the drawing with a different order. [Comparison source](https://github.com/timClicks/turmite-autoresearch/blob/a9dfa4db41fd804621538207b652c955bd8db982/experiments/archive/2026-10-highway-preconditions/results/seeds.tsv#L213) [Evidence and scope](../../SOURCES.md#the-111-fourteen-letter-drawings)

The propagation check holds at move 319,644 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LRLRRRRLRLLRRL.csv) · [Onset window and numbered turns](../../data/fourteen/evidence.zip) · [Verification](../../METHODS.md#the-111-fourteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LRLRRRRLRLLRRL/highway`, `LRLRRRRLRLLRRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLRRRRLRLLRRL` in the evidence tables.

`python3 tools/evidence.py LRLRRRRLRLLRRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLRRRRLRLLRRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLRRRRLRLLRRL 156 -2 -2 293150
```
<!-- /claim-evidence -->
