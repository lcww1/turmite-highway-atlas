# LLLRLRRLRLRRLRRR

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLRLRRLRLRRLRRR) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/772057c078cec028c749.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLLRLRRLRLRRLRRR](../../images/LLLRLRRLRLRRLRRR.png)

| Quantity | Value |
|---|---:|
| First repeating position | 2,258,436 |
| Position and incoming heading | 2,258,437 |
| Full read/write event | 2,258,437 |
| Least period | 636 |
| Displacement (east, north) | (-6, -2) |

**Previously reported.** Volunteer 60,776 is the literal spelling. All three dated maps assign it to highway 2606. The atlas archived the physical trace in v1.30.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=60776&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L60777) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.30.0/data/sixteen/certificates.csv#L2008)

**Drawing and traversal.** 116 edges per shortest spatial repeat. The v1.30.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-224-sixteen-letter-drawings)

The propagation check holds at move 2,280,060 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLLRLRRLRLRRLRRR.csv) · [Onset window and numbered turns](../../data/sixteen/evidence.zip) · [Verification](../../METHODS.md#the-224-sixteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLLRLRRLRLRRLRRR/highway`, `LLLRLRRLRLRRLRRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLRLRRLRLRRLRRR` in the evidence tables.

`python3 tools/evidence.py LLLRLRRLRLRRLRRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLRLRRLRLRRLRRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLRLRRLRLRRLRRR 636 -6 -2 2258437
```
<!-- /claim-evidence -->
