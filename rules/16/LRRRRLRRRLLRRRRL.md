# LRRRRLRRRLLRRRRL

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRRRRLRRRLLRRRRL) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/df7276888aa0f8417046.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LRRRRLRRRLLRRRRL](../../images/LRRRRLRRRLLRRRRL.png)

| Quantity | Value |
|---|---:|
| First repeating position | 10,734,596 |
| Position and incoming heading | 10,734,597 |
| Full read/write event | 10,734,630 |
| Least period | 288 |
| Displacement (east, north) | (-2, -2) |

**Previously reported.** Volunteer 34,337 is the whole-word mirror. All three dated maps assign it to highway 1747. The atlas archived the physical trace in v1.30.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=34337&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L34338) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.30.0/data/sixteen/certificates.csv#L1671)

**Drawing and traversal.** 64 edges per shortest spatial repeat. The v1.30.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-224-sixteen-letter-drawings)

The propagation check holds at move 10,912,032 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LRRRRLRRRLLRRRRL.csv) · [Onset window and numbered turns](../../data/sixteen/evidence.zip) · [Verification](../../METHODS.md#the-224-sixteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LRRRRLRRRLLRRRRL/highway`, `LRRRRLRRRLLRRRRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRRRRLRRRLLRRRRL` in the evidence tables.

`python3 tools/evidence.py LRRRRLRRRLLRRRRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRRRRLRRRLLRRRRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRRRRLRRRLLRRRRL 288 -2 -2 10734630
```
<!-- /claim-evidence -->
