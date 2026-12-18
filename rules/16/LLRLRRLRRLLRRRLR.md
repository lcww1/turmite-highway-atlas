# LLRLRRLRRLLRRRLR

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRLRRLRRLLRRRLR) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/5944eeacb88d32e32d6b.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLRLRRLRRLLRRRLR](../../images/LLRLRRLRRLLRRRLR.png)

| Quantity | Value |
|---|---:|
| First repeating position | 28,366,583 |
| Position and incoming heading | 28,366,584 |
| Full read/write event | 28,366,694 |
| Least period | 282 |
| Displacement (east, north) | (-3, +3) |

**Previously reported.** Volunteer 47,540 is the literal spelling. All three dated maps assign it to highway 2204. The atlas archived the physical trace in v1.30.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=47540&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L47541) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.30.0/data/sixteen/certificates.csv#L1660)

**Drawing and traversal.** 57 edges per shortest spatial repeat. The v1.30.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-224-sixteen-letter-drawings)

The propagation check holds at move 28,395,802 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLRLRRLRRLLRRRLR.csv) · [Onset window and numbered turns](../../data/sixteen/evidence.zip) · [Verification](../../METHODS.md#the-224-sixteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLRLRRLRRLLRRRLR/highway`, `LLRLRRLRRLLRRRLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRLRRLRRLLRRRLR` in the evidence tables.

`python3 tools/evidence.py LLRLRRLRRLLRRRLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRLRRLRRLLRRRLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRLRRLRRLLRRRLR 282 -3 3 28366694
```
<!-- /claim-evidence -->
