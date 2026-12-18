# LRLRRRRLRLLRRLR

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLRRRRLRLLRRLR) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/573736de45d70398578a.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LRLRRRRLRLLRRLR](../../images/LRLRRRRLRLLRRLR.png)

| Quantity | Value |
|---|---:|
| First repeating position | 1,924,254 |
| Position and incoming heading | 1,924,255 |
| Full read/write event | 1,924,396 |
| Least period | 164 |
| Displacement (east, north) | (+2, +2) |

**Previously reported.** Volunteer 22,906 is the literal spelling. All three dated maps assign it to highway 1260. The atlas archived the physical trace in v1.27.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=22906&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L22907) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.27.0/data/fifteen/certificates.csv#L474)

**Drawing and traversal.** 42 edges per shortest spatial repeat. The v1.27.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-154-fifteen-letter-drawings)

The propagation check holds at move 2,015,396 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LRLRRRRLRLLRRLR.csv) · [Onset window and numbered turns](../../data/fifteen/evidence.zip) · [Verification](../../METHODS.md#the-154-fifteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LRLRRRRLRLLRRLR/highway`, `LRLRRRRLRLLRRLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLRRRRLRLLRRLR` in the evidence tables.

`python3 tools/evidence.py LRLRRRRLRLLRRLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLRRRRLRLLRRLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLRRRRLRLLRRLR 164 2 2 1924396
```
<!-- /claim-evidence -->
