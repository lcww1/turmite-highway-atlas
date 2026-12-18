# LRLRLRRLRRRLRRR

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLRLRRLRRRLRRR) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/e5ec656aab45b90659bd.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LRLRLRRLRRRLRRR](../../images/LRLRLRRLRRRLRRR.png)

| Quantity | Value |
|---|---:|
| First repeating position | 28,976 |
| Position and incoming heading | 28,977 |
| Full read/write event | 29,229 |
| Least period | 2,214 |
| Displacement (east, north) | (+7, -17) |

**Previously reported.** Volunteer 30,570 is the literal spelling. All three dated maps assign it to highway 1594. The atlas archived the physical trace in v1.27.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=30570&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L30571) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.27.0/data/fifteen/certificates.csv#L1149)

**Drawing and traversal.** 565 edges per shortest spatial repeat. The v1.27.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-154-fifteen-letter-drawings)

The propagation check holds at move 37,638 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LRLRLRRLRRRLRRR.csv) · [Onset window and numbered turns](../../data/fifteen/evidence.zip) · [Verification](../../METHODS.md#the-154-fifteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LRLRLRRLRRRLRRR/highway`, `LRLRLRRLRRRLRRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLRLRRLRRRLRRR` in the evidence tables.

`python3 tools/evidence.py LRLRLRRLRRRLRRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLRLRRLRRRLRRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLRLRRLRRRLRRR 2214 7 -17 29229
```
<!-- /claim-evidence -->
