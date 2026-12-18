# LRLLLRLLRRRRRLLR

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLLLRLLRRRRRLLR) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/3423d2a4520de1ab1d3a.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LRLLLRLLRRRRRLLR](../../images/LRLLLRLLRRRRRLLR.png)

| Quantity | Value |
|---|---:|
| First repeating position | 60,260,211 |
| Position and incoming heading | 60,260,212 |
| Full read/write event | 60,260,212 |
| Least period | 308 |
| Displacement (east, north) | (-2, -2) |

**Previously reported.** Volunteer 40,738 is the literal spelling. All three dated maps assign it to highway 1999. The atlas archived the physical trace in v1.30.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=40738&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L40739) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.30.0/data/sixteen/certificates.csv#L1723)

**Drawing and traversal.** 89 edges per shortest spatial repeat. The v1.30.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-224-sixteen-letter-drawings)

The propagation check holds at move 60,555,572 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LRLLLRLLRRRRRLLR.csv) · [Onset window and numbered turns](../../data/sixteen/evidence.zip) · [Verification](../../METHODS.md#the-224-sixteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LRLLLRLLRRRRRLLR/highway`, `LRLLLRLLRRRRRLLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLLLRLLRRRRRLLR` in the evidence tables.

`python3 tools/evidence.py LRLLLRLLRRRRRLLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLLLRLLRRRRRLLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLLLRLLRRRRRLLR 308 -2 -2 60260212
```
<!-- /claim-evidence -->
