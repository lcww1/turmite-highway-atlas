# LLLLLLRRLLLRLLRR

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLLLLRRLLLRLLRR) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/a7974519364adde00f04.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLLLLLRRLLLRLLRR](../../images/LLLLLLRRLLLRLLRR.png)

| Quantity | Value |
|---|---:|
| First repeating position | 858,141 |
| Position and incoming heading | 858,142 |
| Full read/write event | 858,165 |
| Least period | 2,508 |
| Displacement (east, north) | (-6, -6) |

**Previously reported.** Volunteer 51,392 is the literal spelling. All three dated maps assign it to highway 2311. The atlas archived the physical trace in v1.30.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=51392&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L51393) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.30.0/data/sixteen/certificates.csv#L2171)

**Drawing and traversal.** 212 edges per shortest spatial repeat. The v1.30.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-224-sixteen-letter-drawings)

The propagation check holds at move 1,286,604 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLLLLLRRLLLRLLRR.csv) · [Onset window and numbered turns](../../data/sixteen/evidence.zip) · [Verification](../../METHODS.md#the-224-sixteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLLLLLRRLLLRLLRR/highway`, `LLLLLLRRLLLRLLRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLLLLRRLLLRLLRR` in the evidence tables.

`python3 tools/evidence.py LLLLLLRRLLLRLLRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLLLLRRLLLRLLRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLLLLRRLLLRLLRR 2508 -6 -6 858165
```
<!-- /claim-evidence -->
