# LLLRLLRRLRLLRRRL

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLRLLRRLRLLRRRL) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/521f5f468b3abb2d80a4.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLLRLLRRLRLLRRRL](../../images/LLLRLLRRLRLLRRRL.png)

| Quantity | Value |
|---|---:|
| First repeating position | 34,657,340 |
| Position and incoming heading | 34,657,341 |
| Full read/write event | 34,657,341 |
| Least period | 2,664 |
| Displacement (east, north) | (-6, -6) |

**Previously reported.** Volunteer 36,151 is the whole-word mirror. All three dated maps assign it to highway 1818. The atlas archived the physical trace in v1.30.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=36151&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L36152) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.30.0/data/sixteen/certificates.csv#L2175)

**Drawing and traversal.** 186 edges per shortest spatial repeat. The v1.30.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-224-sixteen-letter-drawings)

The propagation check holds at move 35,011,176 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLLRLLRRLRLLRRRL.csv) · [Onset window and numbered turns](../../data/sixteen/evidence.zip) · [Verification](../../METHODS.md#the-224-sixteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLLRLLRRLRLLRRRL/highway`, `LLLRLLRRLRLLRRRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLRLLRRLRLLRRRL` in the evidence tables.

`python3 tools/evidence.py LLLRLLRRLRLLRRRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLRLLRRLRLLRRRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLRLLRRLRLLRRRL 2664 -6 -6 34657341
```
<!-- /claim-evidence -->
