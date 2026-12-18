# LRLRRLRRRLLRRLRR

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLRRLRRRLLRRLRR) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/c16c867ed8ae8d4627f7.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LRLRRLRRRLLRRLRR](../../images/LRLRRLRRRLLRRLRR.png)

| Quantity | Value |
|---|---:|
| First repeating position | 17,050,022 |
| Position and incoming heading | 17,050,023 |
| Full read/write event | 17,050,023 |
| Least period | 2,328 |
| Displacement (east, north) | (-6, +18) |

**Previously reported.** Volunteer 55,770 is the literal spelling. All three dated maps assign it to highway 2439. The atlas archived the physical trace in v1.30.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=55770&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L55771) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.30.0/data/sixteen/certificates.csv#L2169)

**Drawing and traversal.** 542 edges per shortest spatial repeat. The v1.30.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-224-sixteen-letter-drawings)

The propagation check holds at move 17,252,248 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LRLRRLRRRLLRRLRR.csv) · [Onset window and numbered turns](../../data/sixteen/evidence.zip) · [Verification](../../METHODS.md#the-224-sixteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LRLRRLRRRLLRRLRR/highway`, `LRLRRLRRRLLRRLRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLRRLRRRLLRRLRR` in the evidence tables.

`python3 tools/evidence.py LRLRRLRRRLLRRLRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLRRLRRRLLRRLRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLRRLRRRLLRRLRR 2328 -6 18 17050023
```
<!-- /claim-evidence -->
