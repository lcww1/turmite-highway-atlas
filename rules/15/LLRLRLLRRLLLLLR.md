# LLRLRLLRRLLLLLR

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRLRLLRRLLLLLR) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/021559c209b2381184e4.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLRLRLLRRLLLLLR](../../images/LLRLRLLRRLLLLLR.png)

| Quantity | Value |
|---|---:|
| First repeating position | 17,489 |
| Position and incoming heading | 17,490 |
| Full read/write event | 17,490 |
| Least period | 448 |
| Displacement (east, north) | (-2, -2) |

**Previously reported.** Volunteer 16,788 is the literal spelling. All three dated maps assign it to highway 1004. The atlas archived the physical trace in v1.27.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=16788&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L16789) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.27.0/data/fifteen/certificates.csv#L1016)

**Drawing and traversal.** 104 edges per shortest spatial repeat. The v1.27.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-154-fifteen-letter-drawings)

The propagation check holds at move 29,120 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLRLRLLRRLLLLLR.csv) · [Onset window and numbered turns](../../data/fifteen/evidence.zip) · [Verification](../../METHODS.md#the-154-fifteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLRLRLLRRLLLLLR/highway`, `LLRLRLLRRLLLLLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRLRLLRRLLLLLR` in the evidence tables.

`python3 tools/evidence.py LLRLRLLRRLLLLLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRLRLLRRLLLLLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRLRLLRRLLLLLR 448 -2 -2 17490
```
<!-- /claim-evidence -->
