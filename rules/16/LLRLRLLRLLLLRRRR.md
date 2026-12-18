# LLRLRLLRLLLLRRRR

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRLRLLRLLLLRRRR) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/48314bddbaac608cda58.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLRLRLLRLLLLRRRR](../../images/LLRLRLLRLLLLRRRR.png)

| Quantity | Value |
|---|---:|
| First repeating position | 94,854,033 |
| Position and incoming heading | 94,854,034 |
| Full read/write event | 94,854,034 |
| Least period | 220 |
| Displacement (east, north) | (+2, -2) |

**Previously reported.** Volunteer 61,588 is the literal spelling. All three dated maps assign it to highway 2646. The atlas archived the physical trace in v1.30.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=61588&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L61589) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.30.0/data/sixteen/certificates.csv#L1378)

**Drawing and traversal.** 57 edges per shortest spatial repeat. The v1.30.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-224-sixteen-letter-drawings)

The propagation check holds at move 95,068,380 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLRLRLLRLLLLRRRR.csv) · [Onset window and numbered turns](../../data/sixteen/evidence.zip) · [Verification](../../METHODS.md#the-224-sixteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLRLRLLRLLLLRRRR/highway`, `LLRLRLLRLLLLRRRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRLRLLRLLLLRRRR` in the evidence tables.

`python3 tools/evidence.py LLRLRLLRLLLLRRRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRLRLLRLLLLRRRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRLRLLRLLLLRRRR 220 2 -2 94854034
```
<!-- /claim-evidence -->
