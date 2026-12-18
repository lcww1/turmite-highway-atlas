# LLLLLLLLLLLLRRLR

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLLLLLLLLLLRRLR) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/002f582fa346b731e5bd.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLLLLLLLLLLLRRLR](../../images/LLLLLLLLLLLLRRLR.png)

| Quantity | Value |
|---|---:|
| First repeating position | 2,417,575 |
| Position and incoming heading | 2,417,576 |
| Full read/write event | 2,417,577 |
| Least period | 2,884 |
| Displacement (east, north) | (-6, -6) |

**Previously reported.** Volunteer 45,056 is the literal spelling. All three dated maps assign it to highway 2109. The atlas archived the physical trace in v1.30.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=45056&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L45057) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.30.0/data/sixteen/certificates.csv#L2179)

**Drawing and traversal.** 180 edges per shortest spatial repeat. The v1.30.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-224-sixteen-letter-drawings)

The propagation check holds at move 2,463,897 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLLLLLLLLLLLRRLR.csv) · [Onset window and numbered turns](../../data/sixteen/evidence.zip) · [Verification](../../METHODS.md#the-224-sixteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLLLLLLLLLLLRRLR/highway`, `LLLLLLLLLLLLRRLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLLLLLLLLLLRRLR` in the evidence tables.

`python3 tools/evidence.py LLLLLLLLLLLLRRLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLLLLLLLLLLRRLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLLLLLLLLLLRRLR 2884 -6 -6 2417577
```
<!-- /claim-evidence -->
