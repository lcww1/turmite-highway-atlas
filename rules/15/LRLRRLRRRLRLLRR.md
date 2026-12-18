# LRLRRLRRRLRLLRR

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLRRLRRRLRLLRR) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/823f1f2dc539f1d3d258.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LRLRRLRRRLRLLRR](../../images/LRLRRLRRRLRLLRR.png)

| Quantity | Value |
|---|---:|
| First repeating position | 4,125 |
| Position and incoming heading | 4,126 |
| Full read/write event | 4,141 |
| Least period | 174 |
| Displacement (east, north) | (-3, +1) |

**Previously reported.** Volunteer 26,074 is the literal spelling. All three dated maps assign it to highway 1399. The atlas archived the physical trace in v1.27.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=26074&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L26075) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.27.0/data/fifteen/certificates.csv#L543)

**Drawing and traversal.** 50 edges per shortest spatial repeat. The v1.27.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-154-fifteen-letter-drawings)

The propagation check holds at move 5,742 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LRLRRLRRRLRLLRR.csv) · [Onset window and numbered turns](../../data/fifteen/evidence.zip) · [Verification](../../METHODS.md#the-154-fifteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LRLRRLRRRLRLLRR/highway`, `LRLRRLRRRLRLLRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLRRLRRRLRLLRR` in the evidence tables.

`python3 tools/evidence.py LRLRRLRRRLRLLRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLRRLRRRLRLLRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLRRLRRRLRLLRR 174 -3 1 4141
```
<!-- /claim-evidence -->
