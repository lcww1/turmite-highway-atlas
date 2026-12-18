# LLLRRLRRRLLLLRRR

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLRRLRRRLLLLRRR) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/48321e8873f0df36c9eb.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLLRRLRRRLLLLRRR](../../images/LLLRRLRRRLLLLRRR.png)

| Quantity | Value |
|---|---:|
| First repeating position | 9,208,169 |
| Position and incoming heading | 9,208,170 |
| Full read/write event | 9,208,172 |
| Least period | 318 |
| Displacement (east, north) | (-3, +3) |

**Previously reported.** Volunteer 57,816 is the literal spelling. All three dated maps assign it to highway 2509. The atlas archived the physical trace in v1.30.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=57816&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L57817) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.30.0/data/sixteen/certificates.csv#L1747)

**Drawing and traversal.** 56 edges per shortest spatial repeat. The v1.30.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-224-sixteen-letter-drawings)

The propagation check holds at move 9,226,558 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLLRRLRRRLLLLRRR.csv) · [Onset window and numbered turns](../../data/sixteen/evidence.zip) · [Verification](../../METHODS.md#the-224-sixteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLLRRLRRRLLLLRRR/highway`, `LLLRRLRRRLLLLRRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLRRLRRRLLLLRRR` in the evidence tables.

`python3 tools/evidence.py LLLRRLRRRLLLLRRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLRRLRRRLLLLRRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLRRLRRRLLLLRRR 318 -3 3 9208172
```
<!-- /claim-evidence -->
