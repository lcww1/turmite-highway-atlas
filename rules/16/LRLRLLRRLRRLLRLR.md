# LRLRLLRRLRRLLRLR

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLRLLRRLRRLLRLR) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/466688fd4734e341f263.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LRLRLLRRLRRLLRLR](../../images/LRLRLLRRLRRLLRLR.png)

| Quantity | Value |
|---|---:|
| First repeating position | 21,019,361 |
| Position and incoming heading | 21,019,362 |
| Full read/write event | 21,019,362 |
| Least period | 228 |
| Displacement (east, north) | (-2, -2) |

**Previously reported.** Volunteer 42,698 is the literal spelling. All three dated maps assign it to highway 1576. The atlas archived the physical trace in v1.30.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=42698&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L42699) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.30.0/data/sixteen/certificates.csv#L1414)

**Drawing and traversal.** 57 edges per shortest spatial repeat. The v1.30.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-224-sixteen-letter-drawings)

The propagation check holds at move 21,246,180 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LRLRLLRRLRRLLRLR.csv) · [Onset window and numbered turns](../../data/sixteen/evidence.zip) · [Verification](../../METHODS.md#the-224-sixteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LRLRLLRRLRRLLRLR/highway`, `LRLRLLRRLRRLLRLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLRLLRRLRRLLRLR` in the evidence tables.

`python3 tools/evidence.py LRLRLLRRLRRLLRLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLRLLRRLRRLLRLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLRLLRRLRRLLRLR 228 -2 -2 21019362
```
<!-- /claim-evidence -->
