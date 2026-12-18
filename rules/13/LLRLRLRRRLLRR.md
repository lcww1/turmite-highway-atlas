# LLRLRLRRRLLRR

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRLRLRRRLLRR) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/e66eb32ce94ad90f4cee.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLRLRLRRRLLRR](../../images/LLRLRLRRRLLRR.png)

| Quantity | Value |
|---|---:|
| First repeating position | 288,478 |
| Position and incoming heading | 288,479 |
| Full read/write event | 288,482 |
| Least period | 754 |
| Displacement (east, north) | (-3, +9) |

**Previously reported.** Volunteer 6,612 is the literal spelling. All three dated maps assign it to highway 469. The atlas archived the physical trace in v1.21.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=6612&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L6613) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.21.0/data/thirteen/certificates.csv#L286)

**Drawing and traversal.** 181 edges per shortest spatial repeat. The v1.21.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-72-thirteen-letter-drawings)

The propagation check holds at move 365,354 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLRLRLRRRLLRR.csv) · [Onset window and numbered turns](../../data/thirteen/evidence.zip) · [Verification](../../METHODS.md#the-72-thirteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLRLRLRRRLLRR/highway`, `LLRLRLRRRLLRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRLRLRRRLLRR` in the evidence tables.

`python3 tools/evidence.py LLRLRLRRRLLRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRLRLRRRLLRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRLRLRRRLLRR 754 -3 9 288482
```
<!-- /claim-evidence -->
