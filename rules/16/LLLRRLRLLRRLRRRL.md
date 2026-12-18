# LLLRRLRLLRRLRRRL

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLRRLRLLRRLRRRL) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/7c6c77d41c3473dc78df.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLLRRLRLLRRLRRRL](../../images/LLLRRLRLLRRLRRRL.png)

| Quantity | Value |
|---|---:|
| First repeating position | 661,693 |
| Position and incoming heading | 661,694 |
| Full read/write event | 661,694 |
| Least period | 696 |
| Displacement (east, north) | (-6, -6) |

**Previously reported.** Volunteer 35,239 is the whole-word mirror. All three dated maps assign it to highway 1776. The atlas archived the physical trace in v1.30.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=35239&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L35240) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.30.0/data/sixteen/certificates.csv#L2026)

**Drawing and traversal.** 128 edges per shortest spatial repeat. The v1.30.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-224-sixteen-letter-drawings)

The propagation check holds at move 832,184 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLLRRLRLLRRLRRRL.csv) · [Onset window and numbered turns](../../data/sixteen/evidence.zip) · [Verification](../../METHODS.md#the-224-sixteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLLRRLRLLRRLRRRL/highway`, `LLLRRLRLLRRLRRRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLRRLRLLRRLRRRL` in the evidence tables.

`python3 tools/evidence.py LLLRRLRLLRRLRRRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLRRLRLLRRLRRRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLRRLRLLRRLRRRL 696 -6 -6 661694
```
<!-- /claim-evidence -->
