# LLRLRLLLRLRLLRR

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRLRLLLRLRLLRR) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/e307b43a70eb87800c98.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLRLRLLLRLRLLRR](../../images/LLRLRLLLRLRLLRR.png)

| Quantity | Value |
|---|---:|
| First repeating position | 7,640,307 |
| Position and incoming heading | 7,640,308 |
| Full read/write event | 7,640,308 |
| Least period | 2,100 |
| Displacement (east, north) | (-14, -14) |

**Previously reported.** Volunteer 25,876 is the literal spelling. All three dated maps assign it to highway 1391. The atlas archived the physical trace in v1.27.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=25876&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L25877) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.27.0/data/fifteen/certificates.csv#L1147)

**Drawing and traversal.** 496 edges per shortest spatial repeat. The v1.27.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-154-fifteen-letter-drawings)

The propagation check holds at move 7,912,500 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLRLRLLLRLRLLRR.csv) · [Onset window and numbered turns](../../data/fifteen/evidence.zip) · [Verification](../../METHODS.md#the-154-fifteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLRLRLLLRLRLLRR/highway`, `LLRLRLLLRLRLLRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRLRLLLRLRLLRR` in the evidence tables.

`python3 tools/evidence.py LLRLRLLLRLRLLRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRLRLLLRLRLLRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRLRLLLRLRLLRR 2100 -14 -14 7640308
```
<!-- /claim-evidence -->
