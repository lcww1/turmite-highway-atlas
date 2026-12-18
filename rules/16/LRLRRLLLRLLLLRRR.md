# LRLRRLLLRLLLLRRR

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLRRLLLRLLLLRRR) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/ba3d8003649f269ff4f0.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LRLRRLLLRLLLLRRR](../../images/LRLRRLLLRLLLLRRR.png)

| Quantity | Value |
|---|---:|
| First repeating position | 1,209 |
| Position and incoming heading | 1,210 |
| Full read/write event | 1,406 |
| Least period | 196 |
| Displacement (east, north) | (-2, +2) |

**Previously reported.** Volunteer 57,626 is the literal spelling. All three dated maps assign it to highway 2503. The atlas archived the physical trace in v1.30.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=57626&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L57627) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.30.0/data/sixteen/certificates.csv#L1187)

**Drawing and traversal.** 50 edges per shortest spatial repeat. The v1.30.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-224-sixteen-letter-drawings)

The propagation check holds at move 1,764 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LRLRRLLLRLLLLRRR.csv) · [Onset window and numbered turns](../../data/sixteen/evidence.zip) · [Verification](../../METHODS.md#the-224-sixteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LRLRRLLLRLLLLRRR/highway`, `LRLRRLLLRLLLLRRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLRRLLLRLLLLRRR` in the evidence tables.

`python3 tools/evidence.py LRLRRLLLRLLLLRRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLRRLLLRLLLLRRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLRRLLLRLLLLRRR 196 -2 2 1406
```
<!-- /claim-evidence -->
