# LRLRLRRLLRLLRLLR

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLRLRRLLRLLRLLR) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/f4c8e6519915f31469da.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LRLRLRRLLRLLRLLR](../../images/LRLRLRRLLRLLRLLR.png)

| Quantity | Value |
|---|---:|
| First repeating position | 2,416,143 |
| Position and incoming heading | 2,416,144 |
| Full read/write event | 2,417,343 |
| Least period | 1,234 |
| Displacement (east, north) | (+7, +5) |

**Previously reported.** Volunteer 37,482 is the literal spelling. All three dated maps assign it to highway 1871. The atlas archived the physical trace in v1.30.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=37482&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L37483) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.30.0/data/sixteen/certificates.csv#L2119)

**Drawing and traversal.** 350 edges per shortest spatial repeat. The v1.30.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-224-sixteen-letter-drawings)

The propagation check holds at move 2,438,207 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LRLRLRRLLRLLRLLR.csv) · [Onset window and numbered turns](../../data/sixteen/evidence.zip) · [Verification](../../METHODS.md#the-224-sixteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LRLRLRRLLRLLRLLR/highway`, `LRLRLRRLLRLLRLLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLRLRRLLRLLRLLR` in the evidence tables.

`python3 tools/evidence.py LRLRLRRLLRLLRLLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLRLRRLLRLLRLLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLRLRRLLRLLRLLR 1234 7 5 2417343
```
<!-- /claim-evidence -->
