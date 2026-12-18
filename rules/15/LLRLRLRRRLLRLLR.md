# LLRLRLRRRLLRLLR

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRLRLRRRLLRLLR) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/847979293967668982ca.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLRLRLRRRLLRLLR](../../images/LLRLRLRRRLLRLLR.png)

| Quantity | Value |
|---|---:|
| First repeating position | 17,814,015 |
| Position and incoming heading | 17,814,016 |
| Full read/write event | 17,814,016 |
| Least period | 1,454 |
| Displacement (east, north) | (-3, +9) |

**Previously reported.** Volunteer 18,900 is the literal spelling. All three dated maps assign it to highway 1106. The atlas archived the physical trace in v1.27.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=18900&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L18901) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.27.0/data/fifteen/certificates.csv#L1135)

**Drawing and traversal.** 348 edges per shortest spatial repeat. The v1.27.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-154-fifteen-letter-drawings)

The propagation check holds at move 17,909,523 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLRLRLRRRLLRLLR.csv) · [Onset window and numbered turns](../../data/fifteen/evidence.zip) · [Verification](../../METHODS.md#the-154-fifteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLRLRLRRRLLRLLR/highway`, `LLRLRLRRRLLRLLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRLRLRRRLLRLLR` in the evidence tables.

`python3 tools/evidence.py LLRLRLRRRLLRLLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRLRLRRRLLRLLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRLRLRRRLLRLLR 1454 -3 9 17814016
```
<!-- /claim-evidence -->
