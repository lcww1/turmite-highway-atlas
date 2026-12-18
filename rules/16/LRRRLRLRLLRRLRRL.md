# LRRRLRLRLLRRLRRL

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRRRLRLRLLRRLRRL) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/5f1862ea95a559bf943f.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LRRRLRLRLLRRLRRL](../../images/LRRRLRLRLLRRLRRL.png)

| Quantity | Value |
|---|---:|
| First repeating position | 27,346 |
| Position and incoming heading | 27,347 |
| Full read/write event | 27,559 |
| Least period | 254 |
| Displacement (east, north) | (-3, -3) |

**Previously reported.** Volunteer 37,713 is the whole-word mirror. All three dated maps assign it to highway 1882. The atlas archived the physical trace in v1.30.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=37713&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L37714) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.30.0/data/sixteen/certificates.csv#L1555)

**Drawing and traversal.** 60 edges per shortest spatial repeat. The v1.30.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-224-sixteen-letter-drawings)

The propagation check holds at move 32,766 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LRRRLRLRLLRRLRRL.csv) · [Onset window and numbered turns](../../data/sixteen/evidence.zip) · [Verification](../../METHODS.md#the-224-sixteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LRRRLRLRLLRRLRRL/highway`, `LRRRLRLRLLRRLRRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRRRLRLRLLRRLRRL` in the evidence tables.

`python3 tools/evidence.py LRRRLRLRLLRRLRRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRRRLRLRLLRRLRRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRRRLRLRLLRRLRRL 254 -3 -3 27559
```
<!-- /claim-evidence -->
