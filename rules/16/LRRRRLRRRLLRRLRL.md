# LRRRRLRRRLLRRLRL

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRRRRLRRRLLRRLRL) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/df7276888aa0f8417046.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LRRRRLRRRLLRRLRL](../../images/LRRRRLRRRLLRRLRL.png)

| Quantity | Value |
|---|---:|
| First repeating position | 6,669,598 |
| Position and incoming heading | 6,669,599 |
| Full read/write event | 6,669,834 |
| Least period | 288 |
| Displacement (east, north) | (-2, +2) |

**Previously reported.** Volunteer 42,529 is the whole-word mirror. All three dated maps assign it to highway 1747. The atlas archived the physical trace in v1.30.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=42529&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L42530) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.30.0/data/sixteen/certificates.csv#L1673)

**Drawing and traversal.** 64 edges per shortest spatial repeat. The v1.30.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-224-sixteen-letter-drawings)

The propagation check holds at move 6,783,264 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LRRRRLRRRLLRRLRL.csv) · [Onset window and numbered turns](../../data/sixteen/evidence.zip) · [Verification](../../METHODS.md#the-224-sixteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LRRRRLRRRLLRRLRL/highway`, `LRRRRLRRRLLRRLRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRRRRLRRRLLRRLRL` in the evidence tables.

`python3 tools/evidence.py LRRRRLRRRLLRRLRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRRRRLRRRLLRRLRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRRRRLRRRLLRRLRL 288 -2 2 6669834
```
<!-- /claim-evidence -->
