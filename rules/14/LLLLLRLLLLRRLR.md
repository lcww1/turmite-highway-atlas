# LLLLLRLLLLRRLR

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLLLRLLLLRRLR) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/831916edc6732246e17f.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLLLLRLLLLRRLR](../../images/LLLLLRLLLLRRLR.png)

| Quantity | Value |
|---|---:|
| First repeating position | 6,265,953 |
| Position and incoming heading | 6,265,954 |
| Full read/write event | 6,265,954 |
| Least period | 4,440 |
| Displacement (east, north) | (-6, +6) |

**Previously reported.** Volunteer 11,296 is the literal spelling. All three dated maps assign it to highway 492378. The atlas archived the physical trace in v1.24.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=11296&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L11297) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.24.0/data/fourteen/certificates.csv#L613)

**Drawing and traversal.** 220 edges per shortest spatial repeat. The v1.24.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-111-fourteen-letter-drawings)

The propagation check holds at move 7,141,080 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLLLLRLLLLRRLR.csv) · [Onset window and numbered turns](../../data/fourteen/evidence.zip) · [Verification](../../METHODS.md#the-111-fourteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLLLLRLLLLRRLR/highway`, `LLLLLRLLLLRRLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLLLRLLLLRRLR` in the evidence tables.

`python3 tools/evidence.py LLLLLRLLLLRRLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLLLRLLLLRRLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLLLRLLLLRRLR 4440 -6 6 6265954
```
<!-- /claim-evidence -->
