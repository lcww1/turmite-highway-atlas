# LLLLLLLLLRLLRRRR

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLLLLLLLRLLRRRR) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/1117ea081014a22f2cda.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLLLLLLLLRLLRRRR](../../images/LLLLLLLLLRLLRRRR.png)

| Quantity | Value |
|---|---:|
| First repeating position | 65,971,919 |
| Position and incoming heading | 65,971,920 |
| Full read/write event | 65,971,933 |
| Least period | 4,340 |
| Displacement (east, north) | (-10, +10) |

**Previously reported.** Volunteer 61,952 is the literal spelling. All three dated maps assign it to highway 2656. The atlas archived the physical trace in v1.30.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=61952&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L61953) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.30.0/data/sixteen/certificates.csv#L2199)

**Drawing and traversal.** 160 edges per shortest spatial repeat. The v1.30.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-224-sixteen-letter-drawings)

The propagation check holds at move 66,000,116 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLLLLLLLLRLLRRRR.csv) · [Onset window and numbered turns](../../data/sixteen/evidence.zip) · [Verification](../../METHODS.md#the-224-sixteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLLLLLLLLRLLRRRR/highway`, `LLLLLLLLLRLLRRRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLLLLLLLRLLRRRR` in the evidence tables.

`python3 tools/evidence.py LLLLLLLLLRLLRRRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLLLLLLLRLLRRRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLLLLLLLRLLRRRR 4340 -10 10 65971933
```
<!-- /claim-evidence -->
