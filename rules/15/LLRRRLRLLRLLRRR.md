# LLRRRLRLLRLLRRR

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRRRLRLLRLLRRR) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/b9854bd2a6e4d62db5b2.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLRRRLRLLRLLRRR](../../images/LLRRRLRLLRLLRRR.png)

| Quantity | Value |
|---|---:|
| First repeating position | 21,068 |
| Position and incoming heading | 21,069 |
| Full read/write event | 21,069 |
| Least period | 2,682 |
| Displacement (east, north) | (-19, +19) |

**Previously reported.** Volunteer 29,276 is the literal spelling. All three dated maps assign it to highway 1543. The atlas archived the physical trace in v1.27.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=29276&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L29277) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.27.0/data/fifteen/certificates.csv#L1155)

**Drawing and traversal.** 574 edges per shortest spatial repeat. The v1.27.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-154-fifteen-letter-drawings)

The propagation check holds at move 24,138 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLRRRLRLLRLLRRR.csv) · [Onset window and numbered turns](../../data/fifteen/evidence.zip) · [Verification](../../METHODS.md#the-154-fifteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLRRRLRLLRLLRRR/highway`, `LLRRRLRLLRLLRRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRRRLRLLRLLRRR` in the evidence tables.

`python3 tools/evidence.py LLRRRLRLLRLLRRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRRRLRLLRLLRRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRRRLRLLRLLRRR 2682 -19 19 21069
```
<!-- /claim-evidence -->
