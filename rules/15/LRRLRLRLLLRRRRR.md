# LRRLRLRLLLRRRRR

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRRLRLRLLLRRRRR) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/9c16f877e18b3e76d221.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LRRLRLRLLLRRRRR](../../images/LRRLRLRLLLRRRRR.png)

| Quantity | Value |
|---|---:|
| First repeating position | 99,958 |
| Position and incoming heading | 99,959 |
| Full read/write event | 100,027 |
| Least period | 120 |
| Displacement (east, north) | (-2, -2) |

**Previously reported.** Volunteer 31,830 is the literal spelling. All three dated maps assign it to highway 1653. The atlas archived the physical trace in v1.27.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=31830&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L31831) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.27.0/data/fifteen/certificates.csv#L328)

**Drawing and traversal.** 36 edges per shortest spatial repeat. The v1.27.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-154-fifteen-letter-drawings)

The propagation check holds at move 123,000 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LRRLRLRLLLRRRRR.csv) · [Onset window and numbered turns](../../data/fifteen/evidence.zip) · [Verification](../../METHODS.md#the-154-fifteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LRRLRLRLLLRRRRR/highway`, `LRRLRLRLLLRRRRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRRLRLRLLLRRRRR` in the evidence tables.

`python3 tools/evidence.py LRRLRLRLLLRRRRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRRLRLRLLLRRRRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRRLRLRLLLRRRRR 120 -2 -2 100027
```
<!-- /claim-evidence -->
