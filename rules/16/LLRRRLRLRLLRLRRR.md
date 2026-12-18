# LLRRRLRLRLLRLRRR

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRRRLRLRLLRLRRR) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/ee51998378a64123a7ba.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLRRRLRLRLLRLRRR](../../images/LLRRRLRLRLLRLRRR.png)

| Quantity | Value |
|---|---:|
| First repeating position | 195,466 |
| Position and incoming heading | 195,467 |
| Full read/write event | 196,108 |
| Least period | 638 |
| Displacement (east, north) | (-5, -5) |

**Previously reported.** Volunteer 59,740 is the literal spelling. All three dated maps assign it to highway 2577. The atlas archived the physical trace in v1.30.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=59740&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L59741) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.30.0/data/sixteen/certificates.csv#L2009)

**Drawing and traversal.** 141 edges per shortest spatial repeat. The v1.30.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-224-sixteen-letter-drawings)

The propagation check holds at move 327,294 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLRRRLRLRLLRLRRR.csv) · [Onset window and numbered turns](../../data/sixteen/evidence.zip) · [Verification](../../METHODS.md#the-224-sixteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLRRRLRLRLLRLRRR/highway`, `LLRRRLRLRLLRLRRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRRRLRLRLLRLRRR` in the evidence tables.

`python3 tools/evidence.py LLRRRLRLRLLRLRRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRRRLRLRLLRLRRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRRRLRLRLLRLRRR 638 -5 -5 196108
```
<!-- /claim-evidence -->
