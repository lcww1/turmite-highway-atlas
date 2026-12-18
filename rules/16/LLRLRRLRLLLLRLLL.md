# LLRLRRLRLLLLRLLL

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRLRRLRLLLLRLLL) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/0d4d01858e0c63023767.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLRLRRLRLLLLRLLL](../../images/LLRLRRLRLLLLRLLL.png)

| Quantity | Value |
|---|---:|
| First repeating position | 629,809 |
| Position and incoming heading | 629,810 |
| Full read/write event | 629,810 |
| Least period | 272 |
| Displacement (east, north) | (-2, +2) |

**Previously reported.** Volunteer 61,259 is the whole-word mirror. All three dated maps assign it to highway 1502. The atlas archived the physical trace in v1.30.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=61259&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L61260) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.30.0/data/sixteen/certificates.csv#L1640)

**Drawing and traversal.** 81 edges per shortest spatial repeat. The v1.30.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-224-sixteen-letter-drawings)

The propagation check holds at move 835,856 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLRLRRLRLLLLRLLL.csv) · [Onset window and numbered turns](../../data/sixteen/evidence.zip) · [Verification](../../METHODS.md#the-224-sixteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLRLRRLRLLLLRLLL/highway`, `LLRLRRLRLLLLRLLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRLRRLRLLLLRLLL` in the evidence tables.

`python3 tools/evidence.py LLRLRRLRLLLLRLLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRLRRLRLLLLRLLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRLRRLRLLLLRLLL 272 -2 2 629810
```
<!-- /claim-evidence -->
