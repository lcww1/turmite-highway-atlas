# LRLRLRLLRRLLLRL

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLRLRLLRRLLLRL) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/f66fe72e039d56f7a0f0.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LRLRLRLLRRLLLRL](../../images/LRLRLRLLRRLLLRL.png)

| Quantity | Value |
|---|---:|
| First repeating position | 11,156,016 |
| Position and incoming heading | 11,156,017 |
| Full read/write event | 11,156,018 |
| Least period | 782 |
| Displacement (east, north) | (-7, +5) |

**Previously reported.** Volunteer 23,765 is the whole-word mirror. All three dated maps assign it to highway 1302. The atlas archived the physical trace in v1.27.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=23765&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L23766) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.27.0/data/fifteen/certificates.csv#L1087)

**Drawing and traversal.** 242 edges per shortest spatial repeat. The v1.27.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-154-fifteen-letter-drawings)

The propagation check holds at move 11,383,086 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LRLRLRLLRRLLLRL.csv) · [Onset window and numbered turns](../../data/fifteen/evidence.zip) · [Verification](../../METHODS.md#the-154-fifteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LRLRLRLLRRLLLRL/highway`, `LRLRLRLLRRLLLRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLRLRLLRRLLLRL` in the evidence tables.

`python3 tools/evidence.py LRLRLRLLRRLLLRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLRLRLLRRLLLRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLRLRLLRRLLLRL 782 -7 5 11156018
```
<!-- /claim-evidence -->
