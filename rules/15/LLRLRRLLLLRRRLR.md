# LLRLRRLLLLRRRLR

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRLRRLLLLRRRLR) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/037c083de5e2d5b5be03.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLRLRRLLLLRRRLR](../../images/LLRLRRLLLLRRRLR.png)

| Quantity | Value |
|---|---:|
| First repeating position | 35,020 |
| Position and incoming heading | 35,021 |
| Full read/write event | 35,021 |
| Least period | 580 |
| Displacement (east, north) | (-2, -2) |

**Previously reported.** Volunteer 23,604 is the literal spelling. All three dated maps assign it to highway 1289. The atlas archived the physical trace in v1.27.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=23604&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L23605) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.27.0/data/fifteen/certificates.csv#L1059)

**Drawing and traversal.** 156 edges per shortest spatial repeat. The v1.27.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-154-fifteen-letter-drawings)

The propagation check holds at move 37,700 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLRLRRLLLLRRRLR.csv) · [Onset window and numbered turns](../../data/fifteen/evidence.zip) · [Verification](../../METHODS.md#the-154-fifteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLRLRRLLLLRRRLR/highway`, `LLRLRRLLLLRRRLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRLRRLLLLRRRLR` in the evidence tables.

`python3 tools/evidence.py LLRLRRLLLLRRRLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRLRRLLLLRRRLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRLRRLLLLRRRLR 580 -2 -2 35021
```
<!-- /claim-evidence -->
