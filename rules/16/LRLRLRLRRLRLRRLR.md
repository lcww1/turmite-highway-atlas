# LRLRLRLRRLRLRRLR

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLRLRLRRLRLRRLR) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/f6d747ca739ea6aaa46d.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LRLRLRLRRLRLRRLR](../../images/LRLRLRLRRLRLRRLR.png)

| Quantity | Value |
|---|---:|
| First repeating position | 51,027,155 |
| Position and incoming heading | 51,027,156 |
| Full read/write event | 51,027,157 |
| Least period | 184 |
| Displacement (east, north) | (-2, +2) |

**Previously reported.** Volunteer 46,506 is the literal spelling. All three dated maps assign it to highway 1155. The atlas archived the physical trace in v1.30.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=46506&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L46507) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.30.0/data/sixteen/certificates.csv#L1098)

**Drawing and traversal.** 59 edges per shortest spatial repeat. The v1.30.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-224-sixteen-letter-drawings)

The propagation check holds at move 51,060,920 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LRLRLRLRRLRLRRLR.csv) · [Onset window and numbered turns](../../data/sixteen/evidence.zip) · [Verification](../../METHODS.md#the-224-sixteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LRLRLRLRRLRLRRLR/highway`, `LRLRLRLRRLRLRRLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLRLRLRRLRLRRLR` in the evidence tables.

`python3 tools/evidence.py LRLRLRLRRLRLRRLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLRLRLRRLRLRRLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLRLRLRRLRLRRLR 184 -2 2 51027157
```
<!-- /claim-evidence -->
