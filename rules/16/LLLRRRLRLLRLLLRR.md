# LLLRRRLRLLRLLLRR

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLRRRLRLLRLLLRR) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/0ae1e844b5f841321e0e.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLLRRRLRLLRLLLRR](../../images/LLLRRRLRLLRLLLRR.png)

| Quantity | Value |
|---|---:|
| First repeating position | 340,713 |
| Position and incoming heading | 340,714 |
| Full read/write event | 340,748 |
| Least period | 302 |
| Displacement (east, north) | (+3, -3) |

**Previously reported.** Volunteer 50,360 is the literal spelling. All three dated maps assign it to highway 2280. The atlas archived the physical trace in v1.30.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=50360&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L50361) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.30.0/data/sixteen/certificates.csv#L1714)

**Drawing and traversal.** 61 edges per shortest spatial repeat. The v1.30.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-224-sixteen-letter-drawings)

The propagation check holds at move 515,715 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLLRRRLRLLRLLLRR.csv) · [Onset window and numbered turns](../../data/sixteen/evidence.zip) · [Verification](../../METHODS.md#the-224-sixteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLLRRRLRLLRLLLRR/highway`, `LLLRRRLRLLRLLLRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLRRRLRLLRLLLRR` in the evidence tables.

`python3 tools/evidence.py LLLRRRLRLLRLLLRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLRRRLRLLRLLLRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLRRRLRLLRLLLRR 302 3 -3 340748
```
<!-- /claim-evidence -->
