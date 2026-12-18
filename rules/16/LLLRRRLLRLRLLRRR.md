# LLLRRRLLRLRLLRRR

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLRRRLLRLRLLRRR) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/97c6770e0cffc7a5ff43.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLLRRRLLRLRLLRRR](../../images/LLLRRRLLRLRLLRRR.png)

| Quantity | Value |
|---|---:|
| First repeating position | 31,138,760 |
| Position and incoming heading | 31,138,761 |
| Full read/write event | 31,139,202 |
| Least period | 1,384 |
| Displacement (east, north) | (+6, -6) |

**Previously reported.** Volunteer 58,680 is the literal spelling. All three dated maps assign it to highway 2553. The atlas archived the physical trace in v1.30.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=58680&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L58681) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.30.0/data/sixteen/certificates.csv#L2140)

**Drawing and traversal.** 216 edges per shortest spatial repeat. The v1.30.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-224-sixteen-letter-drawings)

The propagation check holds at move 31,416,317 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLLRRRLLRLRLLRRR.csv) · [Onset window and numbered turns](../../data/sixteen/evidence.zip) · [Verification](../../METHODS.md#the-224-sixteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLLRRRLLRLRLLRRR/highway`, `LLLRRRLLRLRLLRRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLRRRLLRLRLLRRR` in the evidence tables.

`python3 tools/evidence.py LLLRRRLLRLRLLRRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLRRRLLRLRLLRRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLRRRLLRLRLLRRR 1384 6 -6 31139202
```
<!-- /claim-evidence -->
