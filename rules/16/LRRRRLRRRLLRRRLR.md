# LRRRRLRRRLLRRRLR

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRRRRLRRRLLRRRLR) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/40bd23e31389b9c43bad.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LRRRRLRRRLLRRRLR](../../images/LRRRRLRRRLLRRRLR.png)

| Quantity | Value |
|---|---:|
| First repeating position | 320,388 |
| Position and incoming heading | 320,389 |
| Full read/write event | 320,393 |
| Least period | 432 |
| Displacement (east, north) | (+2, -2) |

**Previously reported.** Volunteer 47,582 is the literal spelling. All three dated maps assign it to highway 2203. The atlas archived the physical trace in v1.30.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=47582&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L47583) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.30.0/data/sixteen/certificates.csv#L1909)

**Drawing and traversal.** 88 edges per shortest spatial repeat. The v1.30.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-224-sixteen-letter-drawings)

The propagation check holds at move 442,800 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LRRRRLRRRLLRRRLR.csv) · [Onset window and numbered turns](../../data/sixteen/evidence.zip) · [Verification](../../METHODS.md#the-224-sixteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LRRRRLRRRLLRRRLR/highway`, `LRRRRLRRRLLRRRLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRRRRLRRRLLRRRLR` in the evidence tables.

`python3 tools/evidence.py LRRRRLRRRLLRRRLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRRRRLRRRLLRRRLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRRRRLRRRLLRRRLR 432 2 -2 320393
```
<!-- /claim-evidence -->
