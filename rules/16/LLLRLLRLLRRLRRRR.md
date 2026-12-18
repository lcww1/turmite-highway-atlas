# LLLRLLRLLRRLRRRR

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLRLLRLLRRLRRRR) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/08be7819ff361ee04b69.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLLRLLRLLRRLRRRR](../../images/LLLRLLRLLRRLRRRR.png)

| Quantity | Value |
|---|---:|
| First repeating position | 476,058 |
| Position and incoming heading | 476,059 |
| Full read/write event | 476,231 |
| Least period | 176 |
| Displacement (east, north) | (+2, -2) |

**Previously reported.** Volunteer 63,048 is the literal spelling. All three dated maps assign it to highway 2215. The atlas archived the physical trace in v1.30.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=63048&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L63049) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.30.0/data/sixteen/certificates.csv#L1068)

**Drawing and traversal.** 38 edges per shortest spatial repeat. The v1.30.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-224-sixteen-letter-drawings)

The propagation check holds at move 540,848 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLLRLLRLLRRLRRRR.csv) · [Onset window and numbered turns](../../data/sixteen/evidence.zip) · [Verification](../../METHODS.md#the-224-sixteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLLRLLRLLRRLRRRR/highway`, `LLLRLLRLLRRLRRRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLRLLRLLRRLRRRR` in the evidence tables.

`python3 tools/evidence.py LLLRLLRLLRRLRRRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLRLLRLLRRLRRRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLRLLRLLRRLRRRR 176 2 -2 476231
```
<!-- /claim-evidence -->
