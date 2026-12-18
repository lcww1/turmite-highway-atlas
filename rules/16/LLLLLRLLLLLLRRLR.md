# LLLLLRLLLLLLRRLR

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLLLRLLLLLLRRLR) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/8f594b3d51effbc0a985.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLLLLRLLLLLLRRLR](../../images/LLLLLRLLLLLLRRLR.png)

| Quantity | Value |
|---|---:|
| First repeating position | 596,101 |
| Position and incoming heading | 596,102 |
| Full read/write event | 596,103 |
| Least period | 432 |
| Displacement (east, north) | (-2, -2) |

**Previously reported.** Volunteer 45,088 is the literal spelling. All three dated maps assign it to highway 2111. The atlas archived the physical trace in v1.30.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=45088&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L45089) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.30.0/data/sixteen/certificates.csv#L1908)

**Drawing and traversal.** 76 edges per shortest spatial repeat. The v1.30.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-224-sixteen-letter-drawings)

The propagation check holds at move 885,168 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLLLLRLLLLLLRRLR.csv) · [Onset window and numbered turns](../../data/sixteen/evidence.zip) · [Verification](../../METHODS.md#the-224-sixteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLLLLRLLLLLLRRLR/highway`, `LLLLLRLLLLLLRRLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLLLRLLLLLLRRLR` in the evidence tables.

`python3 tools/evidence.py LLLLLRLLLLLLRRLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLLLRLLLLLLRRLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLLLRLLLLLLRRLR 432 -2 -2 596103
```
<!-- /claim-evidence -->
