# LLRRRLLLRLLLLR

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRRRLLLRLLLLR) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/1ae01b9bee5a1a769e66.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLRRRLLLRLLLLR](../../images/LLRRRLLLRLLLLR.png)

| Quantity | Value |
|---|---:|
| First repeating position | 40,416,172 |
| Position and incoming heading | 40,416,173 |
| Full read/write event | 40,416,173 |
| Least period | 244 |
| Displacement (east, north) | (+0, +2) |

**Previously reported.** Volunteer 8,476 is the literal spelling. All three dated maps assign it to highway 578. The atlas archived the physical trace in v1.24.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=8476&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L8477) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.24.0/data/fourteen/certificates.csv#L424)

**Drawing and traversal.** 52 edges per shortest spatial repeat. Tim McNamara’s published cycle for RRLLLRRRLRR matches the drawing and ordered cycle. [Comparison source](https://github.com/timClicks/turmite-autoresearch/blob/a9dfa4db41fd804621538207b652c955bd8db982/experiments/archive/2026-10-highway-preconditions/results/seeds.tsv#L260) [Evidence and scope](../../SOURCES.md#the-111-fourteen-letter-drawings)

The propagation check holds at move 40,476,916 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLRRRLLLRLLLLR.csv) · [Onset window and numbered turns](../../data/fourteen/evidence.zip) · [Verification](../../METHODS.md#the-111-fourteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLRRRLLLRLLLLR/highway`, `LLRRRLLLRLLLLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRRRLLLRLLLLR` in the evidence tables.

`python3 tools/evidence.py LLRRRLLLRLLLLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRRRLLLRLLLLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRRRLLLRLLLLR 244 0 2 40416173
```
<!-- /claim-evidence -->
