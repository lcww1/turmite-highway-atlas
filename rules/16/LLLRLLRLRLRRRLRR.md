# LLLRLLRLRLRRRLRR

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLRLLRLRLRRRLRR) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/a6642fa6ec1ccc0da499.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLLRLLRLRLRRRLRR](../../images/LLLRLLRLRLRRRLRR.png)

| Quantity | Value |
|---|---:|
| First repeating position | 21,103 |
| Position and incoming heading | 21,104 |
| Full read/write event | 21,271 |
| Least period | 266 |
| Displacement (east, north) | (-5, +1) |

**Previously reported.** Volunteer 56,648 is the literal spelling. All three dated maps assign it to highway 2470. The atlas archived the physical trace in v1.30.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=56648&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L56649) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.30.0/data/sixteen/certificates.csv#L1616)

**Drawing and traversal.** 62 edges per shortest spatial repeat. The v1.30.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-224-sixteen-letter-drawings)

The propagation check holds at move 34,314 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLLRLLRLRLRRRLRR.csv) · [Onset window and numbered turns](../../data/sixteen/evidence.zip) · [Verification](../../METHODS.md#the-224-sixteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLLRLLRLRLRRRLRR/highway`, `LLLRLLRLRLRRRLRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLRLLRLRLRRRLRR` in the evidence tables.

`python3 tools/evidence.py LLLRLLRLRLRRRLRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLRLLRLRLRRRLRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLRLLRLRLRRRLRR 266 -5 1 21271
```
<!-- /claim-evidence -->
