# LLRLRRLLLLLRLLRR

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRLRRLLLLLRLLRR) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/3d1dfcd893b763b3c874.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLRLRRLLLLLRLLRR](../../images/LLRLRRLLLLLRLLRR.png)

| Quantity | Value |
|---|---:|
| First repeating position | 185,581 |
| Position and incoming heading | 185,582 |
| Full read/write event | 185,849 |
| Least period | 712 |
| Displacement (east, north) | (+2, +2) |

**Previously reported.** Volunteer 51,252 is the literal spelling. All three dated maps assign it to highway 2310. The atlas archived the physical trace in v1.30.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=51252&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L51253) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.30.0/data/sixteen/certificates.csv#L2031)

**Drawing and traversal.** 188 edges per shortest spatial repeat. The v1.30.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-224-sixteen-letter-drawings)

The propagation check holds at move 365,256 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLRLRRLLLLLRLLRR.csv) · [Onset window and numbered turns](../../data/sixteen/evidence.zip) · [Verification](../../METHODS.md#the-224-sixteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLRLRRLLLLLRLLRR/highway`, `LLRLRRLLLLLRLLRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRLRRLLLLLRLLRR` in the evidence tables.

`python3 tools/evidence.py LLRLRRLLLLLRLLRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRLRRLLLLLRLLRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRLRRLLLLLRLLRR 712 2 2 185849
```
<!-- /claim-evidence -->
