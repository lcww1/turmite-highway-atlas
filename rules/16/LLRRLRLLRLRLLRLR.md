# LLRRLRLLRLRLLRLR

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRRLRLLRLRLLRLR) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/b77f37f3cf8308751d88.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLRRLRLLRLRLLRLR](../../images/LLRRLRLLRLRLLRLR.png)

| Quantity | Value |
|---|---:|
| First repeating position | 223,308 |
| Position and incoming heading | 223,309 |
| Full read/write event | 223,310 |
| Least period | 692 |
| Displacement (east, north) | (+6, -6) |

**Previously reported.** Volunteer 42,284 is the literal spelling. All three dated maps assign it to highway 2033. The atlas archived the physical trace in v1.30.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=42284&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L42285) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.30.0/data/sixteen/certificates.csv#L2025)

**Drawing and traversal.** 138 edges per shortest spatial repeat. The v1.30.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-224-sixteen-letter-drawings)

The propagation check holds at move 354,996 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLRRLRLLRLRLLRLR.csv) · [Onset window and numbered turns](../../data/sixteen/evidence.zip) · [Verification](../../METHODS.md#the-224-sixteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLRRLRLLRLRLLRLR/highway`, `LLRRLRLLRLRLLRLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRRLRLLRLRLLRLR` in the evidence tables.

`python3 tools/evidence.py LLRRLRLLRLRLLRLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRRLRLLRLRLLRLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRRLRLLRLRLLRLR 692 6 -6 223310
```
<!-- /claim-evidence -->
