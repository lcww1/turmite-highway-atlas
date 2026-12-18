# LRLRRLLLRRLRLRR

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLRRLLLRRLRLRR) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/e4760a3946800eba61cf.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LRLRRLLLRRLRLRR](../../images/LRLRRLLLRRLRLRR.png)

| Quantity | Value |
|---|---:|
| First repeating position | 1,072,285 |
| Position and incoming heading | 1,072,286 |
| Full read/write event | 1,072,286 |
| Least period | 724 |
| Displacement (east, north) | (+6, +6) |

**Previously reported.** Volunteer 27,418 is the literal spelling. All three dated maps assign it to highway 1465. The atlas archived the physical trace in v1.27.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=27418&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L27419) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.27.0/data/fifteen/certificates.csv#L1079)

**Drawing and traversal.** 141 edges per shortest spatial repeat. The v1.27.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-154-fifteen-letter-drawings)

The propagation check holds at move 1,112,787 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LRLRRLLLRRLRLRR.csv) · [Onset window and numbered turns](../../data/fifteen/evidence.zip) · [Verification](../../METHODS.md#the-154-fifteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LRLRRLLLRRLRLRR/highway`, `LRLRRLLLRRLRLRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLRRLLLRRLRLRR` in the evidence tables.

`python3 tools/evidence.py LRLRRLLLRRLRLRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLRRLLLRRLRLRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLRRLLLRRLRLRR 724 6 6 1072286
```
<!-- /claim-evidence -->
