# LRLLRLRLLRRLLRLR

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLLRLRLLRRLLRLR) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/6922686a7ab8af4961dc.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LRLLRLRLLRRLLRLR](../../images/LRLLRLRLLRRLLRLR.png)

| Quantity | Value |
|---|---:|
| First repeating position | 2,194,665 |
| Position and incoming heading | 2,194,666 |
| Full read/write event | 2,194,666 |
| Least period | 3,400 |
| Displacement (east, north) | (-16, +8) |

**Previously reported.** Volunteer 42,578 is the literal spelling. All three dated maps assign it to highway 2038. The atlas archived the physical trace in v1.30.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=42578&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L42579) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.30.0/data/sixteen/certificates.csv#L2197)

**Drawing and traversal.** 744 edges per shortest spatial repeat. The v1.30.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-224-sixteen-letter-drawings)

The propagation check holds at move 2,614,600 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LRLLRLRLLRRLLRLR.csv) · [Onset window and numbered turns](../../data/sixteen/evidence.zip) · [Verification](../../METHODS.md#the-224-sixteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LRLLRLRLLRRLLRLR/highway`, `LRLLRLRLLRRLLRLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLLRLRLLRRLLRLR` in the evidence tables.

`python3 tools/evidence.py LRLLRLRLLRRLLRLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLLRLRLLRRLLRLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLLRLRLLRRLLRLR 3400 -16 8 2194666
```
<!-- /claim-evidence -->
