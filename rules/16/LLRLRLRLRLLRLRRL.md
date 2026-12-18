# LLRLRLRLRLLRLRRL

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRLRLRLRLLRLRRL) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/a684239320105307f22d.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLRLRLRLRLLRLRRL](../../images/LLRLRLRLRLLRLRRL.png)

| Quantity | Value |
|---|---:|
| First repeating position | 43,314,592 |
| Position and incoming heading | 43,314,593 |
| Full read/write event | 43,314,596 |
| Least period | 310 |
| Displacement (east, north) | (+3, -3) |

**Previously reported.** Volunteer 38,571 is the whole-word mirror. All three dated maps assign it to highway 1919. The atlas archived the physical trace in v1.30.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=38571&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L38572) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.30.0/data/sixteen/certificates.csv#L1730)

**Drawing and traversal.** 76 edges per shortest spatial repeat. The v1.30.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-224-sixteen-letter-drawings)

The propagation check holds at move 43,489,454 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLRLRLRLRLLRLRRL.csv) · [Onset window and numbered turns](../../data/sixteen/evidence.zip) · [Verification](../../METHODS.md#the-224-sixteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLRLRLRLRLLRLRRL/highway`, `LLRLRLRLRLLRLRRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRLRLRLRLLRLRRL` in the evidence tables.

`python3 tools/evidence.py LLRLRLRLRLLRLRRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRLRLRLRLLRLRRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRLRLRLRLLRLRRL 310 3 -3 43314596
```
<!-- /claim-evidence -->
