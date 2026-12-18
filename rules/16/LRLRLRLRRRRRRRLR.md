# LRLRLRLRRRRRRRLR

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLRLRLRRRRRRRLR) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/3417c29ce1ed0809a2a6.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LRLRLRLRRRRRRRLR](../../images/LRLRLRLRRRRRRRLR.png)

| Quantity | Value |
|---|---:|
| First repeating position | 1,098,998 |
| Position and incoming heading | 1,098,999 |
| Full read/write event | 1,099,006 |
| Least period | 27,528 |
| Displacement (east, north) | (+24, +78) |

**Previously reported.** Volunteer 49,066 is the literal spelling. All three dated maps assign it to highway 2246. The atlas archived the physical trace in v1.30.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=49066&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L49067) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.30.0/data/sixteen/certificates.csv#L2218)

**Drawing and traversal.** 7,361 edges per shortest spatial repeat. The v1.30.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-224-sixteen-letter-drawings)

The propagation check holds at move 1,631,210 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LRLRLRLRRRRRRRLR.csv) · [Onset window and numbered turns](../../data/sixteen/evidence.zip) · [Verification](../../METHODS.md#the-224-sixteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LRLRLRLRRRRRRRLR/highway`, `LRLRLRLRRRRRRRLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLRLRLRRRRRRRLR` in the evidence tables.

`python3 tools/evidence.py LRLRLRLRRRRRRRLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLRLRLRRRRRRRLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLRLRLRRRRRRRLR 27528 24 78 1099006
```
<!-- /claim-evidence -->
