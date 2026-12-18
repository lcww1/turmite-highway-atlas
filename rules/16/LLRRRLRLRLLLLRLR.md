# LLRRRLRLRLLLLRLR

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRRRLRLRLLLLRLR) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/3204c99a326a1b0bcdd9.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLRRRLRLRLLLLRLR](../../images/LLRRRLRLRLLLLRLR.png)

| Quantity | Value |
|---|---:|
| First repeating position | 2,489,941 |
| Position and incoming heading | 2,489,942 |
| Full read/write event | 2,489,945 |
| Least period | 2,964 |
| Displacement (east, north) | (+14, -14) |

**Previously reported.** Volunteer 41,308 is the literal spelling. All three dated maps assign it to highway 2003. The atlas archived the physical trace in v1.30.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=41308&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L41309) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.30.0/data/sixteen/certificates.csv#L2181)

**Drawing and traversal.** 610 edges per shortest spatial repeat. The v1.30.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-224-sixteen-letter-drawings)

The propagation check holds at move 2,496,108 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLRRRLRLRLLLLRLR.csv) · [Onset window and numbered turns](../../data/sixteen/evidence.zip) · [Verification](../../METHODS.md#the-224-sixteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLRRRLRLRLLLLRLR/highway`, `LLRRRLRLRLLLLRLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRRRLRLRLLLLRLR` in the evidence tables.

`python3 tools/evidence.py LLRRRLRLRLLLLRLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRRRLRLRLLLLRLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRRRLRLRLLLLRLR 2964 14 -14 2489945
```
<!-- /claim-evidence -->
