# LRRRRLRRRLLRLRRL

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRRRRLRRRLLRLRRL) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/09d5c85a87bc5d1efb74.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LRRRRLRRRLLRLRRL](../../images/LRRRRLRRRLLRLRRL.png)

| Quantity | Value |
|---|---:|
| First repeating position | 19,360,750 |
| Position and incoming heading | 19,360,751 |
| Full read/write event | 19,360,751 |
| Least period | 1,160 |
| Displacement (east, north) | (+6, +6) |

**Previously reported.** Volunteer 38,433 is the whole-word mirror. All three dated maps assign it to highway 1910. The atlas archived the physical trace in v1.30.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=38433&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L38434) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.30.0/data/sixteen/certificates.csv#L2111)

**Drawing and traversal.** 246 edges per shortest spatial repeat. The v1.30.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-224-sixteen-letter-drawings)

The propagation check holds at move 19,600,488 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LRRRRLRRRLLRLRRL.csv) · [Onset window and numbered turns](../../data/sixteen/evidence.zip) · [Verification](../../METHODS.md#the-224-sixteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LRRRRLRRRLLRLRRL/highway`, `LRRRRLRRRLLRLRRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRRRRLRRRLLRLRRL` in the evidence tables.

`python3 tools/evidence.py LRRRRLRRRLLRLRRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRRRRLRRRLLRLRRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRRRRLRRRLLRLRRL 1160 6 6 19360751
```
<!-- /claim-evidence -->
