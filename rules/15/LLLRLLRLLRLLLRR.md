# LLLRLLRLLRLLLRR

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLRLLRLLRLLLRR) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/b616d60ebf7f086ddb11.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLLRLLRLLRLLLRR](../../images/LLLRLLRLLRLLLRR.png)

| Quantity | Value |
|---|---:|
| First repeating position | 17,457,368 |
| Position and incoming heading | 17,457,369 |
| Full read/write event | 17,457,373 |
| Least period | 268 |
| Displacement (east, north) | (-2, +2) |

**Previously reported.** Volunteer 25,160 is the literal spelling. All three dated maps assign it to highway 1359. The atlas archived the physical trace in v1.27.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=25160&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L25161) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.27.0/data/fifteen/certificates.csv#L875)

**Drawing and traversal.** 57 edges per shortest spatial repeat. The v1.27.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-154-fifteen-letter-drawings)

The propagation check holds at move 17,563,916 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLLRLLRLLRLLLRR.csv) · [Onset window and numbered turns](../../data/fifteen/evidence.zip) · [Verification](../../METHODS.md#the-154-fifteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLLRLLRLLRLLLRR/highway`, `LLLRLLRLLRLLLRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLRLLRLLRLLLRR` in the evidence tables.

`python3 tools/evidence.py LLLRLLRLLRLLLRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLRLLRLLRLLLRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLRLLRLLRLLLRR 268 -2 2 17457373
```
<!-- /claim-evidence -->
