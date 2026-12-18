# LLRLRRLRLLRRLRRL

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRLRRLRLLRRLRRL) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/0df9b843780f4cd4211a.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLRLRRLRLLRRLRRL](../../images/LLRLRRLRLLRRLRRL.png)

| Quantity | Value |
|---|---:|
| First repeating position | 6,313,639 |
| Position and incoming heading | 6,313,640 |
| Full read/write event | 6,313,640 |
| Least period | 464 |
| Displacement (east, north) | (+2, -2) |

**Previously reported.** Volunteer 37,707 is the whole-word mirror. All three dated maps assign it to highway 1886. The atlas archived the physical trace in v1.30.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=37707&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L37708) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.30.0/data/sixteen/certificates.csv#L1938)

**Drawing and traversal.** 129 edges per shortest spatial repeat. The v1.30.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-224-sixteen-letter-drawings)

The propagation check holds at move 6,652,368 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLRLRRLRLLRRLRRL.csv) · [Onset window and numbered turns](../../data/sixteen/evidence.zip) · [Verification](../../METHODS.md#the-224-sixteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLRLRRLRLLRRLRRL/highway`, `LLRLRRLRLLRRLRRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRLRRLRLLRRLRRL` in the evidence tables.

`python3 tools/evidence.py LLRLRRLRLLRRLRRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRLRRLRLLRRLRRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRLRRLRLLRRLRRL 464 2 -2 6313640
```
<!-- /claim-evidence -->
