# LRRRLLRLRLLLRRRR

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRRRLLRLRLLLRRRR) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/97bd44fa7b9f368c482a.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LRRRLLRLRLLLRRRR](../../images/LRRRLLRLRLLLRRRR.png)

| Quantity | Value |
|---|---:|
| First repeating position | 1,652 |
| Position and incoming heading | 1,653 |
| Full read/write event | 1,655 |
| Least period | 112 |
| Displacement (east, north) | (-2, +2) |

**Previously reported.** Volunteer 61,774 is the literal spelling. All three dated maps assign it to highway 2638. The atlas archived the physical trace in v1.30.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=61774&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L61775) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.30.0/data/sixteen/certificates.csv#L563)

**Drawing and traversal.** 24 edges per shortest spatial repeat. The v1.30.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-224-sixteen-letter-drawings)

The propagation check holds at move 1,904 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LRRRLLRLRLLLRRRR.csv) · [Onset window and numbered turns](../../data/sixteen/evidence.zip) · [Verification](../../METHODS.md#the-224-sixteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LRRRLLRLRLLLRRRR/highway`, `LRRRLLRLRLLLRRRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRRRLLRLRLLLRRRR` in the evidence tables.

`python3 tools/evidence.py LRRRLLRLRLLLRRRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRRRLLRLRLLLRRRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRRRLLRLRLLLRRRR 112 -2 2 1655
```
<!-- /claim-evidence -->
