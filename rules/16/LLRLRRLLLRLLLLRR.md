# LLRLRRLLLRLLLLRR

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRLRRLLLRLLLLRR) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/8d6b78d53b1856afcc35.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLRLRRLLLRLLLLRR](../../images/LLRLRRLLLRLLLLRR.png)

| Quantity | Value |
|---|---:|
| First repeating position | 1,227,280 |
| Position and incoming heading | 1,227,281 |
| Full read/write event | 1,227,484 |
| Least period | 488 |
| Displacement (east, north) | (+2, -2) |

**Previously reported.** Volunteer 49,716 is the literal spelling. All three dated maps assign it to highway 2263. The atlas archived the physical trace in v1.30.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=49716&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L49717) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.30.0/data/sixteen/certificates.csv#L1951)

**Drawing and traversal.** 132 edges per shortest spatial repeat. The v1.30.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-224-sixteen-letter-drawings)

The propagation check holds at move 1,499,624 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLRLRRLLLRLLLLRR.csv) · [Onset window and numbered turns](../../data/sixteen/evidence.zip) · [Verification](../../METHODS.md#the-224-sixteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLRLRRLLLRLLLLRR/highway`, `LLRLRRLLLRLLLLRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRLRRLLLRLLLLRR` in the evidence tables.

`python3 tools/evidence.py LLRLRRLLLRLLLLRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRLRRLLLRLLLLRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRLRRLLLRLLLLRR 488 2 -2 1227484
```
<!-- /claim-evidence -->
