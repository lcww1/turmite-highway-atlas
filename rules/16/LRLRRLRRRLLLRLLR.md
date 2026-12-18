# LRLRRLRRRLLLRLLR

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLRRLRRRLLLRLLR) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/98a5843bb5dccddd9310.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LRLRRLRRRLLLRLLR](../../images/LRLRRLRRRLLLRLLR.png)

| Quantity | Value |
|---|---:|
| First repeating position | 24,116,581 |
| Position and incoming heading | 24,116,582 |
| Full read/write event | 24,116,591 |
| Least period | 294 |
| Displacement (east, north) | (+1, +3) |

**Previously reported.** Volunteer 37,338 is the literal spelling. All three dated maps assign it to highway 1868. The atlas archived the physical trace in v1.30.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=37338&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L37339) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.30.0/data/sixteen/certificates.csv#L1691)

**Drawing and traversal.** 74 edges per shortest spatial repeat. The v1.30.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-224-sixteen-letter-drawings)

The propagation check holds at move 24,185,126 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LRLRRLRRRLLLRLLR.csv) · [Onset window and numbered turns](../../data/sixteen/evidence.zip) · [Verification](../../METHODS.md#the-224-sixteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LRLRRLRRRLLLRLLR/highway`, `LRLRRLRRRLLLRLLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLRRLRRRLLLRLLR` in the evidence tables.

`python3 tools/evidence.py LRLRRLRRRLLLRLLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLRRLRRRLLLRLLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLRRLRRRLLLRLLR 294 1 3 24116591
```
<!-- /claim-evidence -->
