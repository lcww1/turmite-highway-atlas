# LLLLLRLLLRLRRLR

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLLLRLLLRLRRLR) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/302c530291377ebf3394.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLLLLRLLLRLRRLR](../../images/LLLLLRLLLRLRRLR.png)

| Quantity | Value |
|---|---:|
| First repeating position | 7,431 |
| Position and incoming heading | 7,432 |
| Full read/write event | 8,275 |
| Least period | 908 |
| Displacement (east, north) | (+6, +6) |

**Previously reported.** Volunteer 23,072 is the literal spelling. All three dated maps assign it to highway 1269. The atlas archived the physical trace in v1.27.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=23072&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L23073) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.27.0/data/fifteen/certificates.csv#L1098)

**Drawing and traversal.** 124 edges per shortest spatial repeat. The v1.27.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-154-fifteen-letter-drawings)

The propagation check holds at move 15,436 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLLLLRLLLRLRRLR.csv) · [Onset window and numbered turns](../../data/fifteen/evidence.zip) · [Verification](../../METHODS.md#the-154-fifteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLLLLRLLLRLRRLR/highway`, `LLLLLRLLLRLRRLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLLLRLLLRLRRLR` in the evidence tables.

`python3 tools/evidence.py LLLLLRLLLRLRRLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLLLRLLLRLRRLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLLLRLLLRLRRLR 908 6 6 8275
```
<!-- /claim-evidence -->
