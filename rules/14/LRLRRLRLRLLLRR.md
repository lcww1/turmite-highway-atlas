# LRLRRLRLRLLLRR

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLRRLRLRLLLRR) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/ea01f41180aa71e59364.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LRLRRLRLRLLLRR](../../images/LRLRRLRLRLLLRR.png)

| Quantity | Value |
|---|---:|
| First repeating position | 46,931,826 |
| Position and incoming heading | 46,931,827 |
| Full read/write event | 46,931,827 |
| Least period | 1,232 |
| Displacement (east, north) | (+10, +10) |

**Previously reported.** Volunteer 12,634 is the literal spelling. All three dated maps assign it to highway 804. The atlas archived the physical trace in v1.24.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=12634&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L12635) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.24.0/data/fourteen/certificates.csv#L594)

**Drawing and traversal.** 375 edges per shortest spatial repeat. The v1.24.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-111-fourteen-letter-drawings)

The propagation check holds at move 46,994,529 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LRLRRLRLRLLLRR.csv) · [Onset window and numbered turns](../../data/fourteen/evidence.zip) · [Verification](../../METHODS.md#the-111-fourteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LRLRRLRLRLLLRR/highway`, `LRLRRLRLRLLLRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLRRLRLRLLLRR` in the evidence tables.

`python3 tools/evidence.py LRLRRLRLRLLLRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLRRLRLRLLLRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLRRLRLRLLLRR 1232 10 10 46931827
```
<!-- /claim-evidence -->
