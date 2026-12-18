# LLLLRLRLRLLRLRR

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLLRLRLRLLRLRR) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/0d4b271ca34d2a8ae7a2.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLLLRLRLRLLRLRR](../../images/LLLLRLRLRLLRLRR.png)

| Quantity | Value |
|---|---:|
| First repeating position | 7,236,015 |
| Position and incoming heading | 7,236,016 |
| Full read/write event | 7,236,016 |
| Least period | 702 |
| Displacement (east, north) | (-1, -7) |

**Previously reported.** Volunteer 26,960 is the literal spelling. All three dated maps assign it to highway 1446. The atlas archived the physical trace in v1.27.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=26960&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L26961) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.27.0/data/fifteen/certificates.csv#L1077)

**Drawing and traversal.** 116 edges per shortest spatial repeat. The v1.27.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-154-fifteen-letter-drawings)

The propagation check holds at move 7,343,216 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLLLRLRLRLLRLRR.csv) · [Onset window and numbered turns](../../data/fifteen/evidence.zip) · [Verification](../../METHODS.md#the-154-fifteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLLLRLRLRLLRLRR/highway`, `LLLLRLRLRLLRLRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLLRLRLRLLRLRR` in the evidence tables.

`python3 tools/evidence.py LLLLRLRLRLLRLRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLLRLRLRLLRLRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLLRLRLRLLRLRR 702 -1 -7 7236016
```
<!-- /claim-evidence -->
