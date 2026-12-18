# LRLRLLLRRLRRLRRR

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLRLLLRRLRRLRRR) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/08262939362204f1fa0e.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LRLRLLLRRLRRLRRR](../../images/LRLRLLLRRLRRLRRR.png)

| Quantity | Value |
|---|---:|
| First repeating position | 308,410 |
| Position and incoming heading | 308,411 |
| Full read/write event | 308,429 |
| Least period | 596 |
| Displacement (east, north) | (+6, +2) |

**Previously reported.** Volunteer 60,810 is the literal spelling. All three dated maps assign it to highway 2608. The atlas archived the physical trace in v1.30.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=60810&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L60811) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.30.0/data/sixteen/certificates.csv#L1999)

**Drawing and traversal.** 153 edges per shortest spatial repeat. The v1.30.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-224-sixteen-letter-drawings)

The propagation check holds at move 509,182 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LRLRLLLRRLRRLRRR.csv) · [Onset window and numbered turns](../../data/sixteen/evidence.zip) · [Verification](../../METHODS.md#the-224-sixteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LRLRLLLRRLRRLRRR/highway`, `LRLRLLLRRLRRLRRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLRLLLRRLRRLRRR` in the evidence tables.

`python3 tools/evidence.py LRLRLLLRRLRRLRRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLRLLLRRLRRLRRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLRLLLRRLRRLRRR 596 6 2 308429
```
<!-- /claim-evidence -->
