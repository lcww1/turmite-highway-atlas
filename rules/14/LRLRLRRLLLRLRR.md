# LRLRLRRLLLRLRR

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLRLRRLLLRLRR) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/c81e134b0fc32f68614f.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LRLRLRRLLLRLRR](../../images/LRLRLRRLLLRLRR.png)

| Quantity | Value |
|---|---:|
| First repeating position | 3,673 |
| Position and incoming heading | 3,674 |
| Full read/write event | 3,674 |
| Least period | 472 |
| Displacement (east, north) | (+0, -8) |

**Previously reported.** Volunteer 13,418 is the literal spelling. All three dated maps assign it to highway 833. The atlas archived the physical trace in v1.24.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=13418&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L13419) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.24.0/data/fourteen/certificates.csv#L535)

**Drawing and traversal.** 145 edges per shortest spatial repeat. The v1.24.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-111-fourteen-letter-drawings)

The propagation check holds at move 4,248 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LRLRLRRLLLRLRR.csv) · [Onset window and numbered turns](../../data/fourteen/evidence.zip) · [Verification](../../METHODS.md#the-111-fourteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LRLRLRRLLLRLRR/highway`, `LRLRLRRLLLRLRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLRLRRLLLRLRR` in the evidence tables.

`python3 tools/evidence.py LRLRLRRLLLRLRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLRLRRLLLRLRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLRLRRLLLRLRR 472 0 -8 3674
```
<!-- /claim-evidence -->
