# LRLRRRLRRLLRRLR

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLRRRLRRLLRRLR) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/9b7f5d53099653adc9e7.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LRLRRRLRRLLRRLR](../../images/LRLRRRLRRLLRRLR.png)

| Quantity | Value |
|---|---:|
| First repeating position | 10,463,561 |
| Position and incoming heading | 10,463,562 |
| Full read/write event | 10,463,569 |
| Least period | 1,540 |
| Displacement (east, north) | (+6, -10) |

**Previously reported.** Volunteer 22,970 is the literal spelling. All three dated maps assign it to highway 1266. The atlas archived the physical trace in v1.27.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=22970&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L22971) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.27.0/data/fifteen/certificates.csv#L1139)

**Drawing and traversal.** 331 edges per shortest spatial repeat. The v1.27.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-154-fifteen-letter-drawings)

The propagation check holds at move 10,488,324 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LRLRRRLRRLLRRLR.csv) · [Onset window and numbered turns](../../data/fifteen/evidence.zip) · [Verification](../../METHODS.md#the-154-fifteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LRLRRRLRRLLRRLR/highway`, `LRLRRRLRRLLRRLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLRRRLRRLLRRLR` in the evidence tables.

`python3 tools/evidence.py LRLRRRLRRLLRRLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLRRRLRRLLRRLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLRRRLRRLLRRLR 1540 6 -10 10463569
```
<!-- /claim-evidence -->
