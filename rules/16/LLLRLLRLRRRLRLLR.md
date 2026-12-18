# LLLRLLRLRRRLRLLR

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLRLLRLRRRLRLLR) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/a935842ba49b4cce2515.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLLRLLRLRRRLRLLR](../../images/LLLRLLRLRRRLRLLR.png)

| Quantity | Value |
|---|---:|
| First repeating position | 9,735,097 |
| Position and incoming heading | 9,735,098 |
| Full read/write event | 9,735,439 |
| Least period | 448 |
| Displacement (east, north) | (+2, -4) |

**Previously reported.** Volunteer 38,728 is the literal spelling. All three dated maps assign it to highway 1914. The atlas archived the physical trace in v1.30.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=38728&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L38729) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.30.0/data/sixteen/certificates.csv#L1923)

**Drawing and traversal.** 102 edges per shortest spatial repeat. The v1.30.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-224-sixteen-letter-drawings)

The propagation check holds at move 9,863,616 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLLRLLRLRRRLRLLR.csv) · [Onset window and numbered turns](../../data/sixteen/evidence.zip) · [Verification](../../METHODS.md#the-224-sixteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLLRLLRLRRRLRLLR/highway`, `LLLRLLRLRRRLRLLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLRLLRLRRRLRLLR` in the evidence tables.

`python3 tools/evidence.py LLLRLLRLRRRLRLLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLRLLRLRRRLRLLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLRLLRLRRRLRLLR 448 2 -4 9735439
```
<!-- /claim-evidence -->
