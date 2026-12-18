# LLRLRLLLRLLLLLRR

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRLRLLLRLLLLLRR) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/48314bddbaac608cda58.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLRLRLLLRLLLLLRR](../../images/LLRLRLLLRLLLLLRR.png)

| Quantity | Value |
|---|---:|
| First repeating position | 18,470,114 |
| Position and incoming heading | 18,470,115 |
| Full read/write event | 18,470,119 |
| Least period | 232 |
| Displacement (east, north) | (-2, -2) |

**Previously reported.** Volunteer 49,428 is the literal spelling. All three dated maps assign it to highway 2254. The atlas archived the physical trace in v1.30.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=49428&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L49429) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.30.0/data/sixteen/certificates.csv#L1451)

**Drawing and traversal.** 57 edges per shortest spatial repeat. The v1.30.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-224-sixteen-letter-drawings)

The propagation check holds at move 18,530,536 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLRLRLLLRLLLLLRR.csv) · [Onset window and numbered turns](../../data/sixteen/evidence.zip) · [Verification](../../METHODS.md#the-224-sixteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLRLRLLLRLLLLLRR/highway`, `LLRLRLLLRLLLLLRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRLRLLLRLLLLLRR` in the evidence tables.

`python3 tools/evidence.py LLRLRLLLRLLLLLRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRLRLLLRLLLLLRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRLRLLLRLLLLLRR 232 -2 -2 18470119
```
<!-- /claim-evidence -->
