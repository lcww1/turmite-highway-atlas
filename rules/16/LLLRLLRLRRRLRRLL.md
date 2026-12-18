# LLLRLLRLRRRLRRLL

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLRLLRLRRRLRRLL) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/35a2c8db104c537701fe.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLLRLLRLRRRLRRLL](../../images/LLLRLLRLRRRLRRLL.png)

| Quantity | Value |
|---|---:|
| First repeating position | 32,941,006 |
| Position and incoming heading | 32,941,007 |
| Full read/write event | 32,941,419 |
| Least period | 668 |
| Displacement (east, north) | (-4, -2) |

**Previously reported.** Volunteer 51,383 is the whole-word mirror. All three dated maps assign it to highway 2317. The atlas archived the physical trace in v1.30.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=51383&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L51384) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.30.0/data/sixteen/certificates.csv#L2017)

**Drawing and traversal.** 102 edges per shortest spatial repeat. The v1.30.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-224-sixteen-letter-drawings)

The propagation check holds at move 33,176,220 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLLRLLRLRRRLRRLL.csv) · [Onset window and numbered turns](../../data/sixteen/evidence.zip) · [Verification](../../METHODS.md#the-224-sixteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLLRLLRLRRRLRRLL/highway`, `LLLRLLRLRRRLRRLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLRLLRLRRRLRRLL` in the evidence tables.

`python3 tools/evidence.py LLLRLLRLRRRLRRLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLRLLRLRRRLRRLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLRLLRLRRRLRRLL 668 -4 -2 32941419
```
<!-- /claim-evidence -->
