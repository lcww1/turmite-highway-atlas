# LRRLRLRLRLRRRRR

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRRLRLRLRLRRRRR) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/44cd629aa795c2f342d8.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LRRLRLRLRLRRRRR](../../images/LRRLRLRLRLRRRRR.png)

| Quantity | Value |
|---|---:|
| First repeating position | 13,597,525 |
| Position and incoming heading | 13,597,526 |
| Full read/write event | 13,597,535 |
| Least period | 196 |
| Displacement (east, north) | (+2, +2) |

**Previously reported.** Volunteer 32,086 is the literal spelling. All three dated maps assign it to highway 1666. The atlas archived the physical trace in v1.27.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=32086&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L32087) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.27.0/data/fifteen/certificates.csv#L639)

**Drawing and traversal.** 50 edges per shortest spatial repeat. The v1.27.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-154-fifteen-letter-drawings)

The propagation check holds at move 13,648,068 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LRRLRLRLRLRRRRR.csv) · [Onset window and numbered turns](../../data/fifteen/evidence.zip) · [Verification](../../METHODS.md#the-154-fifteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LRRLRLRLRLRRRRR/highway`, `LRRLRLRLRLRRRRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRRLRLRLRLRRRRR` in the evidence tables.

`python3 tools/evidence.py LRRLRLRLRLRRRRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRRLRLRLRLRRRRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRRLRLRLRLRRRRR 196 2 2 13597535
```
<!-- /claim-evidence -->
