# LLLLLLLRRRLLLRLR

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLLLLLRRRLLLRLR) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/70b8a8bc031d1d0a7ff8.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLLLLLLRRRLLLRLR](../../images/LLLLLLLRRRLLLRLR.png)

| Quantity | Value |
|---|---:|
| First repeating position | 5,106,646 |
| Position and incoming heading | 5,106,647 |
| Full read/write event | 5,106,656 |
| Least period | 1,164 |
| Displacement (east, north) | (+6, -6) |

**Previously reported.** Volunteer 41,856 is the literal spelling. All three dated maps assign it to highway 2023. The atlas archived the physical trace in v1.30.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=41856&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L41857) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.30.0/data/sixteen/certificates.csv#L2112)

**Drawing and traversal.** 120 edges per shortest spatial repeat. The v1.30.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-224-sixteen-letter-drawings)

The propagation check holds at move 5,364,876 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLLLLLLRRRLLLRLR.csv) · [Onset window and numbered turns](../../data/sixteen/evidence.zip) · [Verification](../../METHODS.md#the-224-sixteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLLLLLLRRRLLLRLR/highway`, `LLLLLLLRRRLLLRLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLLLLLRRRLLLRLR` in the evidence tables.

`python3 tools/evidence.py LLLLLLLRRRLLLRLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLLLLLRRRLLLRLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLLLLLRRRLLLRLR 1164 6 -6 5106656
```
<!-- /claim-evidence -->
