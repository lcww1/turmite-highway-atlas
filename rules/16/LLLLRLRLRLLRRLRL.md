# LLLLRLRLRLLRRLRL

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLLRLRLRLLRRLRL) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/9235fce243ca455dc0c2.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLLLRLRLRLLRRLRL](../../images/LLLLRLRLRLLRRLRL.png)

| Quantity | Value |
|---|---:|
| First repeating position | 671 |
| Position and incoming heading | 672 |
| Full read/write event | 793 |
| Least period | 262 |
| Displacement (east, north) | (+3, +3) |

**Previously reported.** Volunteer 42,671 is the whole-word mirror. All three dated maps assign it to highway 2044. The atlas archived the physical trace in v1.30.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=42671&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L42672) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.30.0/data/sixteen/certificates.csv#L1590)

**Drawing and traversal.** 48 edges per shortest spatial repeat. The v1.30.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-224-sixteen-letter-drawings)

The propagation check holds at move 1,310 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLLLRLRLRLLRRLRL.csv) · [Onset window and numbered turns](../../data/sixteen/evidence.zip) · [Verification](../../METHODS.md#the-224-sixteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLLLRLRLRLLRRLRL/highway`, `LLLLRLRLRLLRRLRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLLRLRLRLLRRLRL` in the evidence tables.

`python3 tools/evidence.py LLLLRLRLRLLRRLRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLLRLRLRLLRRLRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLLRLRLRLLRRLRL 262 3 3 793
```
<!-- /claim-evidence -->
