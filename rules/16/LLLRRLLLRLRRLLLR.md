# LLLRRLLLRLRRLLLR

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLRRLLLRLRRLLLR) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/69aeda912165c944361e.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLLRRLLLRLRRLLLR](../../images/LLLRRLLLRLRRLLLR.png)

| Quantity | Value |
|---|---:|
| First repeating position | 10,104,856 |
| Position and incoming heading | 10,104,857 |
| Full read/write event | 10,104,857 |
| Least period | 6,264 |
| Displacement (east, north) | (+18, +18) |

**Previously reported.** Volunteer 36,120 is the literal spelling. All three dated maps assign it to highway 1812. The atlas archived the physical trace in v1.30.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=36120&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L36121) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.30.0/data/sixteen/certificates.csv#L2207)

**Drawing and traversal.** 608 edges per shortest spatial repeat. The v1.30.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-224-sixteen-letter-drawings)

The propagation check holds at move 10,785,912 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLLRRLLLRLRRLLLR.csv) · [Onset window and numbered turns](../../data/sixteen/evidence.zip) · [Verification](../../METHODS.md#the-224-sixteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLLRRLLLRLRRLLLR/highway`, `LLLRRLLLRLRRLLLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLRRLLLRLRRLLLR` in the evidence tables.

`python3 tools/evidence.py LLLRRLLLRLRRLLLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLRRLLLRLRRLLLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLRRLLLRLRRLLLR 6264 18 18 10104857
```
<!-- /claim-evidence -->
