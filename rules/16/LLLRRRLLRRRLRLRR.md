# LLLRRRLLRRRLRLRR

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLRRRLLRRRLRLRR) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/dc5015e441865ade890d.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLLRRRLLRRRLRLRR](../../images/LLLRRRLLRRRLRLRR.png)

| Quantity | Value |
|---|---:|
| First repeating position | 5,359,046 |
| Position and incoming heading | 5,359,047 |
| Full read/write event | 5,359,050 |
| Least period | 22,280 |
| Displacement (east, north) | (+42, -42) |

**Previously reported.** Volunteer 55,096 is the literal spelling. All three dated maps assign it to highway 2424. The atlas archived the physical trace in v1.30.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=55096&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L55097) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.30.0/data/sixteen/certificates.csv#L2215)

**Drawing and traversal.** 2,807 edges per shortest spatial repeat. The v1.30.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-224-sixteen-letter-drawings)

The propagation check holds at move 5,448,200 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLLRRRLLRRRLRLRR.csv) · [Onset window and numbered turns](../../data/sixteen/evidence.zip) · [Verification](../../METHODS.md#the-224-sixteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLLRRRLLRRRLRLRR/highway`, `LLLRRRLLRRRLRLRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLRRRLLRRRLRLRR` in the evidence tables.

`python3 tools/evidence.py LLLRRRLLRRRLRLRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLRRRLLRRRLRLRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLRRRLLRRRLRLRR 22280 42 -42 5359050
```
<!-- /claim-evidence -->
