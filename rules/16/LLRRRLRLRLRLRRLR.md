# LLRRRLRLRLRLRRLR

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRRRLRLRLRLRRLR) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/ecb3477053bfe94b800c.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLRRRLRLRLRLRRLR](../../images/LLRRRLRLRLRLRRLR.png)

| Quantity | Value |
|---|---:|
| First repeating position | 651,968 |
| Position and incoming heading | 651,969 |
| Full read/write event | 651,970 |
| Least period | 390 |
| Displacement (east, north) | (+5, -5) |

**Previously reported.** Volunteer 46,428 is the literal spelling. All three dated maps assign it to highway 2164. The atlas archived the physical trace in v1.30.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=46428&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L46429) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.30.0/data/sixteen/certificates.csv#L1858)

**Drawing and traversal.** 92 edges per shortest spatial repeat. The v1.30.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-224-sixteen-letter-drawings)

The propagation check holds at move 679,302 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLRRRLRLRLRLRRLR.csv) · [Onset window and numbered turns](../../data/sixteen/evidence.zip) · [Verification](../../METHODS.md#the-224-sixteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLRRRLRLRLRLRRLR/highway`, `LLRRRLRLRLRLRRLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRRRLRLRLRLRRLR` in the evidence tables.

`python3 tools/evidence.py LLRRRLRLRLRLRRLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRRRLRLRLRLRRLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRRRLRLRLRLRRLR 390 5 -5 651970
```
<!-- /claim-evidence -->
