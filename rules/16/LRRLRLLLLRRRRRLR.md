# LRRLRLLLLRRRRRLR

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRRLRLLLLRRRRRLR) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/bab07ed6053e9e50b6e5.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LRRLRLLLLRRRRRLR](../../images/LRRLRLLLLRRRRRLR.png)

| Quantity | Value |
|---|---:|
| First repeating position | 620,781 |
| Position and incoming heading | 620,782 |
| Full read/write event | 620,783 |
| Least period | 4,676 |
| Displacement (east, north) | (+10, -10) |

**Previously reported.** Volunteer 48,662 is the literal spelling. All three dated maps assign it to highway 2234. The atlas archived the physical trace in v1.30.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=48662&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L48663) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.30.0/data/sixteen/certificates.csv#L2200)

**Drawing and traversal.** 1,030 edges per shortest spatial repeat. The v1.30.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-224-sixteen-letter-drawings)

The propagation check holds at move 1,201,732 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LRRLRLLLLRRRRRLR.csv) · [Onset window and numbered turns](../../data/sixteen/evidence.zip) · [Verification](../../METHODS.md#the-224-sixteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LRRLRLLLLRRRRRLR/highway`, `LRRLRLLLLRRRRRLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRRLRLLLLRRRRRLR` in the evidence tables.

`python3 tools/evidence.py LRRLRLLLLRRRRRLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRRLRLLLLRRRRRLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRRLRLLLLRRRRRLR 4676 10 -10 620783
```
<!-- /claim-evidence -->
