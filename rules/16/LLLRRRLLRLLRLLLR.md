# LLLRRRLLRLLRLLLR

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLRRRLLRLLRLLLR) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/ecb3477053bfe94b800c.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLLRRRLLRLLRLLLR](../../images/LLLRRRLLRLLRLLLR.png)

| Quantity | Value |
|---|---:|
| First repeating position | 429 |
| Position and incoming heading | 430 |
| Full read/write event | 434 |
| Least period | 354 |
| Displacement (east, north) | (+5, +5) |

**Previously reported.** Volunteer 35,128 is the literal spelling. All three dated maps assign it to highway 1771. The atlas archived the physical trace in v1.30.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=35128&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L35129) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.30.0/data/sixteen/certificates.csv#L1810)

**Drawing and traversal.** 92 edges per shortest spatial repeat. The v1.30.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-224-sixteen-letter-drawings)

The propagation check holds at move 1,062 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLLRRRLLRLLRLLLR.csv) · [Onset window and numbered turns](../../data/sixteen/evidence.zip) · [Verification](../../METHODS.md#the-224-sixteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLLRRRLLRLLRLLLR/highway`, `LLLRRRLLRLLRLLLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLRRRLLRLLRLLLR` in the evidence tables.

`python3 tools/evidence.py LLLRRRLLRLLRLLLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLRRRLLRLLRLLLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLRRRLLRLLRLLLR 354 5 5 434
```
<!-- /claim-evidence -->
