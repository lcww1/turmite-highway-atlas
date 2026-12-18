# LLLRLLRLRRLRLR

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLRLLRLRRLRLR) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/441e84a8d21501e72ad7.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLLRLLRLRRLRLR](../../images/LLLRLLRLRRLRLR.png)

| Quantity | Value |
|---|---:|
| First repeating position | 464,495 |
| Position and incoming heading | 464,496 |
| Full read/write event | 464,519 |
| Least period | 552 |
| Displacement (east, north) | (-6, -4) |

**Previously reported.** Volunteer 11,080 is the literal spelling. All three dated maps assign it to highway 716. The atlas archived the physical trace in v1.24.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=11080&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L11081) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.24.0/data/fourteen/certificates.csv#L549)

**Drawing and traversal.** 109 edges per shortest spatial repeat. The v1.24.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-111-fourteen-letter-drawings)

The propagation check holds at move 471,592 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLLRLLRLRRLRLR.csv) · [Onset window and numbered turns](../../data/fourteen/evidence.zip) · [Verification](../../METHODS.md#the-111-fourteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLLRLLRLRRLRLR/highway`, `LLLRLLRLRRLRLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLRLLRLRRLRLR` in the evidence tables.

`python3 tools/evidence.py LLLRLLRLRRLRLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLRLLRLRRLRLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLRLLRLRRLRLR 552 -6 -4 464519
```
<!-- /claim-evidence -->
