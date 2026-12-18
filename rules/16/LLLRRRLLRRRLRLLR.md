# LLLRRRLLRRRLRLLR

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLRRRLLRRRLRLLR) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/6fb52dcff3ba5ee132e9.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLLRRRLLRRRLRLLR](../../images/LLLRRRLLRRRLRLLR.png)

| Quantity | Value |
|---|---:|
| First repeating position | 4,849 |
| Position and incoming heading | 4,850 |
| Full read/write event | 4,851 |
| Least period | 556 |
| Displacement (east, north) | (-6, +6) |

**Previously reported.** Volunteer 38,712 is the literal spelling. All three dated maps assign it to highway 1911. The atlas archived the physical trace in v1.30.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=38712&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L38713) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.30.0/data/sixteen/certificates.csv#L1979)

**Drawing and traversal.** 116 edges per shortest spatial repeat. The v1.30.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-224-sixteen-letter-drawings)

The propagation check holds at move 9,452 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLLRRRLLRRRLRLLR.csv) · [Onset window and numbered turns](../../data/sixteen/evidence.zip) · [Verification](../../METHODS.md#the-224-sixteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLLRRRLLRRRLRLLR/highway`, `LLLRRRLLRRRLRLLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLRRRLLRRRLRLLR` in the evidence tables.

`python3 tools/evidence.py LLLRRRLLRRRLRLLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLRRRLLRRRLRLLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLRRRLLRRRLRLLR 556 -6 6 4851
```
<!-- /claim-evidence -->
