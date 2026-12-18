# LLRRRLRLLRLLRLLR

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRRRLRLLRLLRLLR) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/0e68be85f97929262b19.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLRRRLRLLRLLRLLR](../../images/LLRRRLRLLRLLRLLR.png)

| Quantity | Value |
|---|---:|
| First repeating position | 9,714 |
| Position and incoming heading | 9,715 |
| Full read/write event | 9,715 |
| Least period | 1,090 |
| Displacement (east, north) | (+7, +7) |

**Previously reported.** Volunteer 37,468 is the literal spelling. All three dated maps assign it to highway 1870. The atlas archived the physical trace in v1.30.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=37468&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L37469) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.30.0/data/sixteen/certificates.csv#L2099)

**Drawing and traversal.** 191 edges per shortest spatial repeat. The v1.30.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-224-sixteen-letter-drawings)

The propagation check holds at move 18,530 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLRRRLRLLRLLRLLR.csv) · [Onset window and numbered turns](../../data/sixteen/evidence.zip) · [Verification](../../METHODS.md#the-224-sixteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLRRRLRLLRLLRLLR/highway`, `LLRRRLRLLRLLRLLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRRRLRLLRLLRLLR` in the evidence tables.

`python3 tools/evidence.py LLRRRLRLLRLLRLLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRRRLRLLRLLRLLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRRRLRLLRLLRLLR 1090 7 7 9715
```
<!-- /claim-evidence -->
