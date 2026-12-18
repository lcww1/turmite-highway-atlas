# LLRLRRLRLLLLLLRR

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRLRRLRLLLLLLRR) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/e7ea8fd4052b48ed6d40.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLRLRRLRLLLLLLRR](../../images/LLRLRRLRLLLLLLRR.png)

| Quantity | Value |
|---|---:|
| First repeating position | 371,685 |
| Position and incoming heading | 371,686 |
| Full read/write event | 371,818 |
| Least period | 272 |
| Displacement (east, north) | (+2, -2) |

**Previously reported.** Volunteer 49,332 is the literal spelling. All three dated maps assign it to highway 1232. The atlas archived the physical trace in v1.30.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=49332&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L49333) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.30.0/data/sixteen/certificates.csv#L1633)

**Drawing and traversal.** 72 edges per shortest spatial repeat. The v1.30.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-224-sixteen-letter-drawings)

The propagation check holds at move 557,328 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLRLRRLRLLLLLLRR.csv) · [Onset window and numbered turns](../../data/sixteen/evidence.zip) · [Verification](../../METHODS.md#the-224-sixteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLRLRRLRLLLLLLRR/highway`, `LLRLRRLRLLLLLLRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRLRRLRLLLLLLRR` in the evidence tables.

`python3 tools/evidence.py LLRLRRLRLLLLLLRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRLRRLRLLLLLLRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRLRRLRLLLLLLRR 272 2 -2 371818
```
<!-- /claim-evidence -->
