# LLRLRLLLLRLRLR

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRLRLLLLRLRLR) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/a616a0585601235caedf.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLRLRLLLLRLRLR](../../images/LLRLRLLLLRLRLR.png)

| Quantity | Value |
|---|---:|
| First repeating position | 2,261,477 |
| Position and incoming heading | 2,261,478 |
| Full read/write event | 2,261,509 |
| Least period | 220 |
| Displacement (east, north) | (-2, +2) |

**Previously reported.** Volunteer 10,772 is the literal spelling. All three dated maps assign it to highway 700. The atlas archived the physical trace in v1.24.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=10772&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L10773) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.24.0/data/fourteen/certificates.csv#L390)

**Drawing and traversal.** 52 edges per shortest spatial repeat. The v1.24.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-111-fourteen-letter-drawings)

The propagation check holds at move 2,478,300 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLRLRLLLLRLRLR.csv) · [Onset window and numbered turns](../../data/fourteen/evidence.zip) · [Verification](../../METHODS.md#the-111-fourteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLRLRLLLLRLRLR/highway`, `LLRLRLLLLRLRLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRLRLLLLRLRLR` in the evidence tables.

`python3 tools/evidence.py LLRLRLLLLRLRLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRLRLLLLRLRLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRLRLLLLRLRLR 220 -2 2 2261509
```
<!-- /claim-evidence -->
