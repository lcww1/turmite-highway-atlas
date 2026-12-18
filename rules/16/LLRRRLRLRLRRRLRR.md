# LLRRRLRLRLRRRLRR

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRRRLRLRLRRRLRR) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/7ea35e351a3f95872145.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLRRRLRLRLRRRLRR](../../images/LLRRRLRLRLRRRLRR.png)

| Quantity | Value |
|---|---:|
| First repeating position | 66,020,715 |
| Position and incoming heading | 66,020,716 |
| Full read/write event | 66,020,723 |
| Least period | 10,656 |
| Displacement (east, north) | (-24, -32) |

**Previously reported.** Volunteer 56,668 is the literal spelling. All three dated maps assign it to highway 2472. The atlas archived the physical trace in v1.30.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=56668&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L56669) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.30.0/data/sixteen/certificates.csv#L2210)

**Drawing and traversal.** 1,830 edges per shortest spatial repeat. The v1.30.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-224-sixteen-letter-drawings)

The propagation check holds at move 66,163,104 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLRRRLRLRLRRRLRR.csv) · [Onset window and numbered turns](../../data/sixteen/evidence.zip) · [Verification](../../METHODS.md#the-224-sixteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLRRRLRLRLRRRLRR/highway`, `LLRRRLRLRLRRRLRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRRRLRLRLRRRLRR` in the evidence tables.

`python3 tools/evidence.py LLRRRLRLRLRRRLRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRRRLRLRLRRRLRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRRRLRLRLRRRLRR 10656 -24 -32 66020723
```
<!-- /claim-evidence -->
