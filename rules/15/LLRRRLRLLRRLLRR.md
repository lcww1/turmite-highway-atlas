# LLRRRLRLLRRLLRR

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRRRLRLLRRLLRR) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/025f10dbf16b12e6ca7b.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLRRRLRLLRRLLRR](../../images/LLRRRLRLLRRLLRR.png)

| Quantity | Value |
|---|---:|
| First repeating position | 740 |
| Position and incoming heading | 741 |
| Full read/write event | 741 |
| Least period | 610 |
| Displacement (east, north) | (-9, -9) |

**Previously reported.** Volunteer 26,204 is the literal spelling. All three dated maps assign it to highway 1408. The atlas archived the physical trace in v1.27.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=26204&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L26205) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.27.0/data/fifteen/certificates.csv#L1063)

**Drawing and traversal.** 151 edges per shortest spatial repeat. The v1.27.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-154-fifteen-letter-drawings)

The propagation check holds at move 1,220 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLRRRLRLLRRLLRR.csv) · [Onset window and numbered turns](../../data/fifteen/evidence.zip) · [Verification](../../METHODS.md#the-154-fifteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLRRRLRLLRRLLRR/highway`, `LLRRRLRLLRRLLRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRRRLRLLRRLLRR` in the evidence tables.

`python3 tools/evidence.py LLRRRLRLLRRLLRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRRRLRLLRRLLRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRRRLRLLRRLLRR 610 -9 -9 741
```
<!-- /claim-evidence -->
