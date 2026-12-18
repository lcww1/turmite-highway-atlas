# LLLRRLRLLLRRLLR

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLRRLRLLLRRLLR) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/6b44b887fac64cff3c1f.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLLRRLRLLLRRLLR](../../images/LLLRRLRLLLRRLLR.png)

| Quantity | Value |
|---|---:|
| First repeating position | 123,746 |
| Position and incoming heading | 123,747 |
| Full read/write event | 123,839 |
| Least period | 644 |
| Displacement (east, north) | (-6, -6) |

**Previously reported.** Volunteer 19,544 is the literal spelling. All three dated maps assign it to highway 1126. The atlas archived the physical trace in v1.27.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=19544&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L19545) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.27.0/data/fifteen/certificates.csv#L1067)

**Drawing and traversal.** 121 edges per shortest spatial repeat. The v1.27.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-154-fifteen-letter-drawings)

The propagation check holds at move 165,508 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLLRRLRLLLRRLLR.csv) · [Onset window and numbered turns](../../data/fifteen/evidence.zip) · [Verification](../../METHODS.md#the-154-fifteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLLRRLRLLLRRLLR/highway`, `LLLRRLRLLLRRLLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLRRLRLLLRRLLR` in the evidence tables.

`python3 tools/evidence.py LLLRRLRLLLRRLLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLRRLRLLLRRLLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLRRLRLLLRRLLR 644 -6 -6 123839
```
<!-- /claim-evidence -->
