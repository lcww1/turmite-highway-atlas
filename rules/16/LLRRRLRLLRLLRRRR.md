# LLRRRLRLLRLLRRRR

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRRRLRLLRLLRRRR) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/9c7d039e42b54f83c567.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLRRRLRLLRLLRRRR](../../images/LLRRRLRLLRLLRRRR.png)

| Quantity | Value |
|---|---:|
| First repeating position | 2,075 |
| Position and incoming heading | 2,076 |
| Full read/write event | 2,076 |
| Least period | 514 |
| Displacement (east, north) | (+7, -7) |

**Previously reported.** Volunteer 62,044 is the literal spelling. All three dated maps assign it to highway 2648. The atlas archived the physical trace in v1.30.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=62044&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L62045) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.30.0/data/sixteen/certificates.csv#L1959)

**Drawing and traversal.** 132 edges per shortest spatial repeat. The v1.30.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-224-sixteen-letter-drawings)

The propagation check holds at move 4,626 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLRRRLRLLRLLRRRR.csv) · [Onset window and numbered turns](../../data/sixteen/evidence.zip) · [Verification](../../METHODS.md#the-224-sixteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLRRRLRLLRLLRRRR/highway`, `LLRRRLRLLRLLRRRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRRRLRLLRLLRRRR` in the evidence tables.

`python3 tools/evidence.py LLRRRLRLLRLLRRRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRRRLRLLRLLRRRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRRRLRLLRLLRRRR 514 7 -7 2076
```
<!-- /claim-evidence -->
