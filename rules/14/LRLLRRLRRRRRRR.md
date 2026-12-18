# LRLLRRLRRRRRRR

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLLRRLRRRRRRR) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/e04f2cc3d259d85b552b.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LRLLRRLRRRRRRR](../../images/LRLLRRLRRRRRRR.png)

| Quantity | Value |
|---|---:|
| First repeating position | 98,432,253 |
| Position and incoming heading | 98,432,254 |
| Full read/write event | 98,432,522 |
| Least period | 860 |
| Displacement (east, north) | (+2, -6) |

**Previously reported.** Volunteer 16,306 is the literal spelling. All three dated maps assign it to highway 997. The atlas archived the physical trace in v1.24.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=16306&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L16307) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.24.0/data/fourteen/certificates.csv#L576)

**Drawing and traversal.** 233 edges per shortest spatial repeat. The v1.24.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-111-fourteen-letter-drawings)

The propagation check holds at move 98,485,544 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LRLLRRLRRRRRRR.csv) · [Onset window and numbered turns](../../data/fourteen/evidence.zip) · [Verification](../../METHODS.md#the-111-fourteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LRLLRRLRRRRRRR/highway`, `LRLLRRLRRRRRRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLLRRLRRRRRRR` in the evidence tables.

`python3 tools/evidence.py LRLLRRLRRRRRRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLLRRLRRRRRRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLLRRLRRRRRRR 860 2 -6 98432522
```
<!-- /claim-evidence -->
