# LLLRLRRLRLLRLLLL

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLRLRRLRLLRLLLL) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/fe47daa2da1a9c0cb422.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLLRLRRLRLLRLLLL](../../images/LLLRLRRLRLLRLLLL.png)

| Quantity | Value |
|---|---:|
| First repeating position | 16,149 |
| Position and incoming heading | 16,150 |
| Full read/write event | 16,154 |
| Least period | 912 |
| Displacement (east, north) | (-6, +6) |

**Previously reported.** Volunteer 63,127 is the whole-word mirror. All three dated maps assign it to highway 2681. The atlas archived the physical trace in v1.30.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=63127&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L63128) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.30.0/data/sixteen/certificates.csv#L2071)

**Drawing and traversal.** 160 edges per shortest spatial repeat. The v1.30.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-224-sixteen-letter-drawings)

The propagation check holds at move 30,096 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLLRLRRLRLLRLLLL.csv) · [Onset window and numbered turns](../../data/sixteen/evidence.zip) · [Verification](../../METHODS.md#the-224-sixteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLLRLRRLRLLRLLLL/highway`, `LLLRLRRLRLLRLLLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLRLRRLRLLRLLLL` in the evidence tables.

`python3 tools/evidence.py LLLRLRRLRLLRLLLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLRLRRLRLLRLLLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLRLRRLRLLRLLLL 912 -6 6 16154
```
<!-- /claim-evidence -->
