# LLRLRLLLRLRLLRRL

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRLRLLLRLRLLRRL) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/ca97b5ebba1ea412fa3c.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLRLRLLLRLRLLRRL](../../images/LLRLRLLLRLRLLRRL.png)

| Quantity | Value |
|---|---:|
| First repeating position | 55,341,920 |
| Position and incoming heading | 55,341,921 |
| Full read/write event | 55,341,924 |
| Least period | 2,572 |
| Displacement (east, north) | (+14, +14) |

**Previously reported.** Volunteer 39,659 is the whole-word mirror. All three dated maps assign it to highway 1966. The atlas archived the physical trace in v1.30.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=39659&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L39660) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.30.0/data/sixteen/certificates.csv#L2173)

**Drawing and traversal.** 620 edges per shortest spatial repeat. The v1.30.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-224-sixteen-letter-drawings)

The propagation check holds at move 55,592,920 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLRLRLLLRLRLLRRL.csv) · [Onset window and numbered turns](../../data/sixteen/evidence.zip) · [Verification](../../METHODS.md#the-224-sixteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLRLRLLLRLRLLRRL/highway`, `LLRLRLLLRLRLLRRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRLRLLLRLRLLRRL` in the evidence tables.

`python3 tools/evidence.py LLRLRLLLRLRLLRRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRLRLLLRLRLLRRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRLRLLLRLRLLRRL 2572 14 14 55341924
```
<!-- /claim-evidence -->
