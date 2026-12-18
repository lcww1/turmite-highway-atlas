# LRLLLRRLRLLRRLR

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLLLRRLRLLRRLR) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/2e53904650317cc0d723.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LRLLLRRLRLLRRLR](../../images/LRLLLRRLRLLRRLR.png)

| Quantity | Value |
|---|---:|
| First repeating position | 170,320 |
| Position and incoming heading | 170,321 |
| Full read/write event | 170,325 |
| Least period | 140 |
| Displacement (east, north) | (-2, -2) |

**Previously reported.** Volunteer 22,882 is the literal spelling. All three dated maps assign it to highway 1257. The atlas archived the physical trace in v1.27.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=22882&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L22883) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.27.0/data/fifteen/certificates.csv#L398)

**Drawing and traversal.** 41 edges per shortest spatial repeat. The v1.27.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-154-fifteen-letter-drawings)

The propagation check holds at move 286,860 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LRLLLRRLRLLRRLR.csv) · [Onset window and numbered turns](../../data/fifteen/evidence.zip) · [Verification](../../METHODS.md#the-154-fifteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LRLLLRRLRLLRRLR/highway`, `LRLLLRRLRLLRRLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLLLRRLRLLRRLR` in the evidence tables.

`python3 tools/evidence.py LRLLLRRLRLLRRLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLLLRRLRLLRRLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLLLRRLRLLRRLR 140 -2 -2 170325
```
<!-- /claim-evidence -->
