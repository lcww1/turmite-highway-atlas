# LLRLRLRLLLRRLRLR

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRLRLRLLLRRLRLR) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/3dc998eea5902d5cd025.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLRLRLRLLLRRLRLR](../../images/LLRLRLRLLLRRLRLR.png)

| Quantity | Value |
|---|---:|
| First repeating position | 17,219,595 |
| Position and incoming heading | 17,219,596 |
| Full read/write event | 17,219,596 |
| Least period | 180 |
| Displacement (east, north) | (-2, +2) |

**Previously reported.** Volunteer 44,116 is the literal spelling. All three dated maps assign it to highway 2092. The atlas archived the physical trace in v1.30.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=44116&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L44117) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.30.0/data/sixteen/certificates.csv#L1074)

**Drawing and traversal.** 46 edges per shortest spatial repeat. The v1.30.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-224-sixteen-letter-drawings)

The propagation check holds at move 17,326,260 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLRLRLRLLLRRLRLR.csv) · [Onset window and numbered turns](../../data/sixteen/evidence.zip) · [Verification](../../METHODS.md#the-224-sixteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLRLRLRLLLRRLRLR/highway`, `LLRLRLRLLLRRLRLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRLRLRLLLRRLRLR` in the evidence tables.

`python3 tools/evidence.py LLRLRLRLLLRRLRLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRLRLRLLLRRLRLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRLRLRLLLRRLRLR 180 -2 2 17219596
```
<!-- /claim-evidence -->
