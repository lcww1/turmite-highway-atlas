# LLRRRLRLRLLRRLRR

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRRRLRLRLLRRLRR) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/3e1450bfa8af9830726c.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLRRRLRLRLLRRLRR](../../images/LLRRRLRLRLLRRLRR.png)

| Quantity | Value |
|---|---:|
| First repeating position | 25,151,786 |
| Position and incoming heading | 25,151,787 |
| Full read/write event | 25,151,805 |
| Least period | 1,042 |
| Displacement (east, north) | (-7, -7) |

**Previously reported.** Volunteer 55,644 is the literal spelling. All three dated maps assign it to highway 2437. The atlas archived the physical trace in v1.30.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=55644&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L55645) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.30.0/data/sixteen/certificates.csv#L2089)

**Drawing and traversal.** 205 edges per shortest spatial repeat. The v1.30.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-224-sixteen-letter-drawings)

The propagation check holds at move 25,228,125 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLRRRLRLRLLRRLRR.csv) · [Onset window and numbered turns](../../data/sixteen/evidence.zip) · [Verification](../../METHODS.md#the-224-sixteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLRRRLRLRLLRRLRR/highway`, `LLRRRLRLRLLRRLRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRRRLRLRLLRRLRR` in the evidence tables.

`python3 tools/evidence.py LLRRRLRLRLLRRLRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRRRLRLRLLRRLRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRRRLRLRLLRRLRR 1042 -7 -7 25151805
```
<!-- /claim-evidence -->
