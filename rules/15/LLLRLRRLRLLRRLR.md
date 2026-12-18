# LLLRLRRLRLLRRLR

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLRLRRLRLLRRLR) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/789ee1c48c40354f0cf5.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLLRLRRLRLLRRLR](../../images/LLLRLRRLRLLRRLR.png)

| Quantity | Value |
|---|---:|
| First repeating position | 7,861,576 |
| Position and incoming heading | 7,861,577 |
| Full read/write event | 7,861,624 |
| Least period | 1,320 |
| Displacement (east, north) | (+6, +6) |

**Previously reported.** Volunteer 22,888 is the literal spelling. All three dated maps assign it to highway 1262. The atlas archived the physical trace in v1.27.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=22888&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L22889) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.27.0/data/fifteen/certificates.csv#L1130)

**Drawing and traversal.** 197 edges per shortest spatial repeat. The v1.27.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-154-fifteen-letter-drawings)

The propagation check holds at move 7,886,120 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLLRLRRLRLLRRLR.csv) · [Onset window and numbered turns](../../data/fifteen/evidence.zip) · [Verification](../../METHODS.md#the-154-fifteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLLRLRRLRLLRRLR/highway`, `LLLRLRRLRLLRRLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLRLRRLRLLRRLR` in the evidence tables.

`python3 tools/evidence.py LLLRLRRLRLLRRLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLRLRRLRLLRRLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLRLRRLRLLRRLR 1320 6 6 7861624
```
<!-- /claim-evidence -->
