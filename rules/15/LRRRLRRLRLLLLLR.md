# LRRRLRRLRLLLLLR

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRRRLRRLRLLLLLR) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/196fbb3820c4c8a1555f.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LRRRLRRLRLLLLLR](../../images/LRRRLRRLRLLLLLR.png)

| Quantity | Value |
|---|---:|
| First repeating position | 6,962,114 |
| Position and incoming heading | 6,962,115 |
| Full read/write event | 6,962,120 |
| Least period | 8,164 |
| Displacement (east, north) | (-6, -30) |

**Previously reported.** Volunteer 16,750 is the literal spelling. All three dated maps assign it to highway 1003. The atlas archived the physical trace in v1.27.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=16750&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L16751) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.27.0/data/fifteen/certificates.csv#L1165)

**Drawing and traversal.** 1,556 edges per shortest spatial repeat. The v1.27.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-154-fifteen-letter-drawings)

The propagation check holds at move 7,183,775 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LRRRLRRLRLLLLLR.csv) · [Onset window and numbered turns](../../data/fifteen/evidence.zip) · [Verification](../../METHODS.md#the-154-fifteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LRRRLRRLRLLLLLR/highway`, `LRRRLRRLRLLLLLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRRRLRRLRLLLLLR` in the evidence tables.

`python3 tools/evidence.py LRRRLRRLRLLLLLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRRRLRRLRLLLLLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRRRLRRLRLLLLLR 8164 -6 -30 6962120
```
<!-- /claim-evidence -->
