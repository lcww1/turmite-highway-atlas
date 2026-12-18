# LLLRLRRLLLRLLRLR

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLRLRRLLLRLLRLR) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/0909bd58bed1ead8ce4a.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLLRLRRLLLRLLRLR](../../images/LLLRLRRLLLRLLRLR.png)

| Quantity | Value |
|---|---:|
| First repeating position | 21,525,643 |
| Position and incoming heading | 21,525,644 |
| Full read/write event | 21,525,644 |
| Least period | 856 |
| Displacement (east, north) | (-6, +6) |

**Previously reported.** Volunteer 42,088 is the literal spelling. All three dated maps assign it to highway 2032. The atlas archived the physical trace in v1.30.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=42088&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L42089) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.30.0/data/sixteen/certificates.csv#L2062)

**Drawing and traversal.** 142 edges per shortest spatial repeat. The v1.30.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-224-sixteen-letter-drawings)

The propagation check holds at move 21,768,341 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLLRLRRLLLRLLRLR.csv) · [Onset window and numbered turns](../../data/sixteen/evidence.zip) · [Verification](../../METHODS.md#the-224-sixteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLLRLRRLLLRLLRLR/highway`, `LLLRLRRLLLRLLRLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLRLRRLLLRLLRLR` in the evidence tables.

`python3 tools/evidence.py LLLRLRRLLLRLLRLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLRLRRLLLRLLRLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLRLRRLLLRLLRLR 856 -6 6 21525644
```
<!-- /claim-evidence -->
