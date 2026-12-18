# LLLRLLRRLRLLLRR

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLRLLRRLRLLLRR) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/217d830c1b68379d70b1.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLLRLLRRLRLLLRR](../../images/LLLRLLRRLRLLLRR.png)

| Quantity | Value |
|---|---:|
| First repeating position | 4,797,645 |
| Position and incoming heading | 4,797,646 |
| Full read/write event | 4,797,646 |
| Least period | 11,424 |
| Displacement (east, north) | (-6, +6) |

**Previously reported.** Volunteer 25,288 is the literal spelling. All three dated maps assign it to highway 492382. The atlas archived the physical trace in v1.27.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=25288&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L25289) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.27.0/data/fifteen/certificates.csv#L1168)

**Drawing and traversal.** 770 edges per shortest spatial repeat. The v1.27.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-154-fifteen-letter-drawings)

The propagation check holds at move 5,473,696 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLLRLLRRLRLLLRR.csv) · [Onset window and numbered turns](../../data/fifteen/evidence.zip) · [Verification](../../METHODS.md#the-154-fifteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLLRLLRRLRLLLRR/highway`, `LLLRLLRRLRLLLRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLRLLRRLRLLLRR` in the evidence tables.

`python3 tools/evidence.py LLLRLLRRLRLLLRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLRLLRRLRLLLRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLRLLRRLRLLLRR 11424 -6 6 4797646
```
<!-- /claim-evidence -->
