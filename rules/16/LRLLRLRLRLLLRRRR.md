# LRLLRLRLRLLLRRRR

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLLRLRLRLLLRRRR) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/e41e8a638534490ea2a7.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LRLLRLRLRLLLRRRR](../../images/LRLLRLRLRLLLRRRR.png)

| Quantity | Value |
|---|---:|
| First repeating position | 4,083 |
| Position and incoming heading | 4,084 |
| Full read/write event | 4,931 |
| Least period | 1,026 |
| Displacement (east, north) | (+7, +9) |

**Previously reported.** Volunteer 61,778 is the literal spelling. All three dated maps assign it to highway 2639. The atlas archived the physical trace in v1.30.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=61778&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L61779) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.30.0/data/sixteen/certificates.csv#L2085)

**Drawing and traversal.** 270 edges per shortest spatial repeat. The v1.30.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-224-sixteen-letter-drawings)

The propagation check holds at move 5,130 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LRLLRLRLRLLLRRRR.csv) · [Onset window and numbered turns](../../data/sixteen/evidence.zip) · [Verification](../../METHODS.md#the-224-sixteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LRLLRLRLRLLLRRRR/highway`, `LRLLRLRLRLLLRRRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLLRLRLRLLLRRRR` in the evidence tables.

`python3 tools/evidence.py LRLLRLRLRLLLRRRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLLRLRLRLLLRRRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLLRLRLRLLLRRRR 1026 7 9 4931
```
<!-- /claim-evidence -->
