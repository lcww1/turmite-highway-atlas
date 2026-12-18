# LRLRRRRLLLRRRLR

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLRRRRLLLRRRLR) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/573736de45d70398578a.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LRLRRRRLLLRRRLR](../../images/LRLRRRRLLLRRRLR.png)

| Quantity | Value |
|---|---:|
| First repeating position | 186,516 |
| Position and incoming heading | 186,517 |
| Full read/write event | 186,647 |
| Least period | 168 |
| Displacement (east, north) | (-2, +2) |

**Previously reported.** Volunteer 23,674 is the literal spelling. All three dated maps assign it to highway 1293. The atlas archived the physical trace in v1.27.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=23674&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L23675) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.27.0/data/fifteen/certificates.csv#L501)

**Drawing and traversal.** 42 edges per shortest spatial repeat. The v1.27.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-154-fifteen-letter-drawings)

The propagation check holds at move 344,232 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LRLRRRRLLLRRRLR.csv) · [Onset window and numbered turns](../../data/fifteen/evidence.zip) · [Verification](../../METHODS.md#the-154-fifteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LRLRRRRLLLRRRLR/highway`, `LRLRRRRLLLRRRLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLRRRRLLLRRRLR` in the evidence tables.

`python3 tools/evidence.py LRLRRRRLLLRRRLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLRRRRLLLRRRLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLRRRRLLLRRRLR 168 -2 2 186647
```
<!-- /claim-evidence -->
