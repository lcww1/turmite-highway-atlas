# LLRLRLLRRLLLRRRR

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRLRLLRRLLLRRRR) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/c11e27360610fda174f1.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLRLRLLRRLLLRRRR](../../images/LLRLRLLRRLLLRRRR.png)

| Quantity | Value |
|---|---:|
| First repeating position | 3,264,379 |
| Position and incoming heading | 3,264,380 |
| Full read/write event | 3,264,381 |
| Least period | 260 |
| Displacement (east, north) | (-2, +2) |

**Previously reported.** Volunteer 61,844 is the literal spelling. All three dated maps assign it to highway 65. The atlas archived the physical trace in v1.30.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=61844&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L61845) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.30.0/data/sixteen/certificates.csv#L1586)

**Drawing and traversal.** 58 edges per shortest spatial repeat. The v1.30.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-224-sixteen-letter-drawings)

The propagation check holds at move 3,461,380 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLRLRLLRRLLLRRRR.csv) · [Onset window and numbered turns](../../data/sixteen/evidence.zip) · [Verification](../../METHODS.md#the-224-sixteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLRLRLLRRLLLRRRR/highway`, `LLRLRLLRRLLLRRRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRLRLLRRLLLRRRR` in the evidence tables.

`python3 tools/evidence.py LLRLRLLRRLLLRRRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRLRLLRRLLLRRRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRLRLLRRLLLRRRR 260 -2 2 3264381
```
<!-- /claim-evidence -->
