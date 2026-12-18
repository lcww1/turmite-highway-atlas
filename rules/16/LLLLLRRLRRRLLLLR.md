# LLLLLRRLRRRLLLLR

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLLLRRLRRRLLLLR) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/5eae7b50a4990da3fdae.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLLLLRRLRRRLLLLR](../../images/LLLLLRRLRRRLLLLR.png)

| Quantity | Value |
|---|---:|
| First repeating position | 102,914 |
| Position and incoming heading | 102,915 |
| Full read/write event | 102,916 |
| Least period | 1,172 |
| Displacement (east, north) | (+6, -6) |

**Previously reported.** Volunteer 34,656 is the literal spelling. All three dated maps assign it to highway 1759. The atlas archived the physical trace in v1.30.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=34656&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L34657) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.30.0/data/sixteen/certificates.csv#L2113)

**Drawing and traversal.** 152 edges per shortest spatial repeat. The v1.30.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-224-sixteen-letter-drawings)

The propagation check holds at move 151,188 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLLLLRRLRRRLLLLR.csv) · [Onset window and numbered turns](../../data/sixteen/evidence.zip) · [Verification](../../METHODS.md#the-224-sixteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLLLLRRLRRRLLLLR/highway`, `LLLLLRRLRRRLLLLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLLLRRLRRRLLLLR` in the evidence tables.

`python3 tools/evidence.py LLLLLRRLRRRLLLLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLLLRRLRRRLLLLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLLLRRLRRRLLLLR 1172 6 -6 102916
```
<!-- /claim-evidence -->
