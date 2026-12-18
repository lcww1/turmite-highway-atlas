# LRLLLRLRRLLLLLR

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLLLRLRRLLLLLR) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/a04d6e658d5bd9abcfaa.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LRLLLRLRRLLLLLR](../../images/LRLLLRLRRLLLLLR.png)

| Quantity | Value |
|---|---:|
| First repeating position | 24,184,075 |
| Position and incoming heading | 24,184,076 |
| Full read/write event | 24,184,077 |
| Least period | 928 |
| Displacement (east, north) | (-6, -6) |

**Previously reported.** Volunteer 16,802 is the literal spelling. All three dated maps assign it to highway 1008. The atlas archived the physical trace in v1.27.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=16802&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L16803) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.27.0/data/fifteen/certificates.csv#L1100)

**Drawing and traversal.** 230 edges per shortest spatial repeat. The v1.27.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-154-fifteen-letter-drawings)

The propagation check holds at move 24,232,839 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LRLLLRLRRLLLLLR.csv) · [Onset window and numbered turns](../../data/fifteen/evidence.zip) · [Verification](../../METHODS.md#the-154-fifteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LRLLLRLRRLLLLLR/highway`, `LRLLLRLRRLLLLLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLLLRLRRLLLLLR` in the evidence tables.

`python3 tools/evidence.py LRLLLRLRRLLLLLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLLLRLRRLLLLLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLLLRLRRLLLLLR 928 -6 -6 24184077
```
<!-- /claim-evidence -->
