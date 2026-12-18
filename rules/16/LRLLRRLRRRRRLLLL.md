# LRLLRRLRRRRRLLLL

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLLRRLRRRRRLLLL) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/2dc49937408864bb824b.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LRLLRRLRRRRRLLLL](../../images/LRLLRRLRRRRRLLLL.png)

| Quantity | Value |
|---|---:|
| First repeating position | 19,075,075 |
| Position and incoming heading | 19,075,076 |
| Full read/write event | 19,075,076 |
| Least period | 1,140 |
| Displacement (east, north) | (-6, -2) |

**Previously reported.** Volunteer 61,517 is the whole-word mirror. All three dated maps assign it to highway 2633. The atlas archived the physical trace in v1.30.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=61517&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L61518) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.30.0/data/sixteen/certificates.csv#L2109)

**Drawing and traversal.** 297 edges per shortest spatial repeat. The v1.30.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-224-sixteen-letter-drawings)

The propagation check holds at move 19,262,580 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LRLLRRLRRRRRLLLL.csv) · [Onset window and numbered turns](../../data/sixteen/evidence.zip) · [Verification](../../METHODS.md#the-224-sixteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LRLLRRLRRRRRLLLL/highway`, `LRLLRRLRRRRRLLLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLLRRLRRRRRLLLL` in the evidence tables.

`python3 tools/evidence.py LRLLRRLRRRRRLLLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLLRRLRRRRRLLLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLLRRLRRRRRLLLL 1140 -6 -2 19075076
```
<!-- /claim-evidence -->
