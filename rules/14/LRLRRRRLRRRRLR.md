# LRLRRRRLRRRRLR

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLRRRRLRRRRLR) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/46fd515ecb6ac86f6179.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LRLRRRRLRRRRLR](../../images/LRLRRRRLRRRRLR.png)

| Quantity | Value |
|---|---:|
| First repeating position | 229,381 |
| Position and incoming heading | 229,382 |
| Full read/write event | 229,416 |
| Least period | 292 |
| Displacement (east, north) | (-2, -2) |

**Previously reported.** Volunteer 12,154 is the literal spelling. All three dated maps assign it to highway 779. The atlas archived the physical trace in v1.24.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=12154&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L12155) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.24.0/data/fourteen/certificates.csv#L473)

**Drawing and traversal.** 55 edges per shortest spatial repeat. The v1.24.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-111-fourteen-letter-drawings)

The propagation check holds at move 299,300 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LRLRRRRLRRRRLR.csv) · [Onset window and numbered turns](../../data/fourteen/evidence.zip) · [Verification](../../METHODS.md#the-111-fourteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LRLRRRRLRRRRLR/highway`, `LRLRRRRLRRRRLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLRRRRLRRRRLR` in the evidence tables.

`python3 tools/evidence.py LRLRRRRLRRRRLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLRRRRLRRRRLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLRRRRLRRRRLR 292 -2 -2 229416
```
<!-- /claim-evidence -->
