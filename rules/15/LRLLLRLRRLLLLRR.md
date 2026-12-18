# LRLLLRLRRLLLLRR

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLLLRLRRLLLLRR) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/5a8147c2c116296841ba.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LRLLLRLRRLLLLRR](../../images/LRLLLRLRRLLLLRR.png)

| Quantity | Value |
|---|---:|
| First repeating position | 1,689,898 |
| Position and incoming heading | 1,689,899 |
| Full read/write event | 1,689,992 |
| Least period | 1,100 |
| Displacement (east, north) | (+6, -6) |

**Previously reported.** Volunteer 24,994 is the literal spelling. All three dated maps assign it to highway 1349. The atlas archived the physical trace in v1.27.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=24994&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L24995) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.27.0/data/fifteen/certificates.csv#L1112)

**Drawing and traversal.** 251 edges per shortest spatial repeat. The v1.27.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-154-fifteen-letter-drawings)

The propagation check holds at move 2,066,164 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LRLLLRLRRLLLLRR.csv) · [Onset window and numbered turns](../../data/fifteen/evidence.zip) · [Verification](../../METHODS.md#the-154-fifteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LRLLLRLRRLLLLRR/highway`, `LRLLLRLRRLLLLRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLLLRLRRLLLLRR` in the evidence tables.

`python3 tools/evidence.py LRLLLRLRRLLLLRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLLLRLRRLLLLRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLLLRLRRLLLLRR 1100 6 -6 1689992
```
<!-- /claim-evidence -->
