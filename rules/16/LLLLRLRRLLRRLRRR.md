# LLLLRLRRLLRRLRRR

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLLRLRRLLRRLRRR) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/367c236caedf968d3d06.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLLLRLRRLLRRLRRR](../../images/LLLLRLRRLLRRLRRR.png)

| Quantity | Value |
|---|---:|
| First repeating position | 40,471,429 |
| Position and incoming heading | 40,471,430 |
| Full read/write event | 40,471,436 |
| Least period | 2,826 |
| Displacement (east, north) | (-7, -7) |

**Previously reported.** Volunteer 60,624 is the literal spelling. All three dated maps assign it to highway 2607. The atlas archived the physical trace in v1.30.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=60624&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L60625) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.30.0/data/sixteen/certificates.csv#L2177)

**Drawing and traversal.** 331 edges per shortest spatial repeat. The v1.30.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-224-sixteen-letter-drawings)

The propagation check holds at move 41,136,426 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLLLRLRRLLRRLRRR.csv) · [Onset window and numbered turns](../../data/sixteen/evidence.zip) · [Verification](../../METHODS.md#the-224-sixteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLLLRLRRLLRRLRRR/highway`, `LLLLRLRRLLRRLRRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLLRLRRLLRRLRRR` in the evidence tables.

`python3 tools/evidence.py LLLLRLRRLLRRLRRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLLRLRRLLRRLRRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLLRLRRLLRRLRRR 2826 -7 -7 40471436
```
<!-- /claim-evidence -->
