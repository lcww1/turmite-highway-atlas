# LRLLLRLRRLLLLRRR

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLLLRLRRLLLLRRR) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/f5cb17a094254f9ce7de.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LRLLLRLRRLLLLRRR](../../images/LRLLLRLRRLLLLRRR.png)

| Quantity | Value |
|---|---:|
| First repeating position | 94,156,008 |
| Position and incoming heading | 94,156,009 |
| Full read/write event | 94,156,009 |
| Least period | 1,112 |
| Displacement (east, north) | (-6, +6) |

**Previously reported.** Volunteer 57,762 is the literal spelling. All three dated maps assign it to highway 2520. The atlas archived the physical trace in v1.30.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=57762&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L57763) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.30.0/data/sixteen/certificates.csv#L2101)

**Drawing and traversal.** 251 edges per shortest spatial repeat. The v1.30.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-224-sixteen-letter-drawings)

The propagation check holds at move 94,322,270 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LRLLLRLRRLLLLRRR.csv) · [Onset window and numbered turns](../../data/sixteen/evidence.zip) · [Verification](../../METHODS.md#the-224-sixteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LRLLLRLRRLLLLRRR/highway`, `LRLLLRLRRLLLLRRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLLLRLRRLLLLRRR` in the evidence tables.

`python3 tools/evidence.py LRLLLRLRRLLLLRRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLLLRLRRLLLLRRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLLLRLRRLLLLRRR 1112 -6 6 94156009
```
<!-- /claim-evidence -->
