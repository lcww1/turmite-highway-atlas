# LLRLRRLRLLLLLLR

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRLRRLRLLLLLLR) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/c432cfcd0212b6aa7924.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLRLRRLRLLLLLLR](../../images/LLRLRRLRLLLLLLR.png)

| Quantity | Value |
|---|---:|
| First repeating position | 572,889 |
| Position and incoming heading | 572,890 |
| Full read/write event | 572,890 |
| Least period | 1,392 |
| Displacement (east, north) | (+6, +6) |

**Previously reported.** Volunteer 16,564 is the literal spelling. All three dated maps assign it to highway 996. The atlas archived the physical trace in v1.27.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=16564&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L16565) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.27.0/data/fifteen/certificates.csv#L1132)

**Drawing and traversal.** 129 edges per shortest spatial repeat. The v1.27.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-154-fifteen-letter-drawings)

The propagation check holds at move 714,096 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLRLRRLRLLLLLLR.csv) · [Onset window and numbered turns](../../data/fifteen/evidence.zip) · [Verification](../../METHODS.md#the-154-fifteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLRLRRLRLLLLLLR/highway`, `LLRLRRLRLLLLLLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRLRRLRLLLLLLR` in the evidence tables.

`python3 tools/evidence.py LLRLRRLRLLLLLLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRLRRLRLLLLLLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRLRRLRLLLLLLR 1392 6 6 572890
```
<!-- /claim-evidence -->
