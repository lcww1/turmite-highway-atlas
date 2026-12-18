# LRLRLRRLLRLLLRRR

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLRLRRLLRLLLRRR) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/e0268424b2fec76b3f46.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LRLRLRRLLRLLLRRR](../../images/LRLRLRRLLRLLLRRR.png)

| Quantity | Value |
|---|---:|
| First repeating position | 5,674,586 |
| Position and incoming heading | 5,674,587 |
| Full read/write event | 5,674,587 |
| Least period | 780 |
| Displacement (east, north) | (-8, +0) |

**Previously reported.** Volunteer 57,962 is the literal spelling. All three dated maps assign it to highway 2517. The atlas archived the physical trace in v1.30.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=57962&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L57963) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.30.0/data/sixteen/certificates.csv#L2052)

**Drawing and traversal.** 205 edges per shortest spatial repeat. The v1.30.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-224-sixteen-letter-drawings)

The propagation check holds at move 5,791,500 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LRLRLRRLLRLLLRRR.csv) · [Onset window and numbered turns](../../data/sixteen/evidence.zip) · [Verification](../../METHODS.md#the-224-sixteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LRLRLRRLLRLLLRRR/highway`, `LRLRLRRLLRLLLRRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLRLRRLLRLLLRRR` in the evidence tables.

`python3 tools/evidence.py LRLRLRRLLRLLLRRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLRLRRLLRLLLRRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLRLRRLLRLLLRRR 780 -8 0 5674587
```
<!-- /claim-evidence -->
