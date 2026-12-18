# LRRLRLLRRRLLRLRR

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRRLRLLRRRLLRLRR) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/726b56b3e925c47b2b0f.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LRRLRLLRRRLLRLRR](../../images/LRRLRLLRRRLLRLRR.png)

| Quantity | Value |
|---|---:|
| First repeating position | 64,662,596 |
| Position and incoming heading | 64,662,597 |
| Full read/write event | 64,662,597 |
| Least period | 458 |
| Displacement (east, north) | (+3, +3) |

**Previously reported.** Volunteer 54,166 is the literal spelling. All three dated maps assign it to highway 2404. The atlas archived the physical trace in v1.30.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=54166&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L54167) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.30.0/data/sixteen/certificates.csv#L1932)

**Drawing and traversal.** 103 edges per shortest spatial repeat. The v1.30.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-224-sixteen-letter-drawings)

The propagation check holds at move 64,877,616 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LRRLRLLRRRLLRLRR.csv) · [Onset window and numbered turns](../../data/sixteen/evidence.zip) · [Verification](../../METHODS.md#the-224-sixteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LRRLRLLRRRLLRLRR/highway`, `LRRLRLLRRRLLRLRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRRLRLLRRRLLRLRR` in the evidence tables.

`python3 tools/evidence.py LRRLRLLRRRLLRLRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRRLRLLRRRLLRLRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRRLRLLRRRLLRLRR 458 3 3 64662597
```
<!-- /claim-evidence -->
