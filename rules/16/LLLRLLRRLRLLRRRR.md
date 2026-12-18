# LLLRLLRRLRLLRRRR

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLRLLRRLRLLRRRR) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/74b135d207408814b7a5.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLLRLLRRLRLLRRRR](../../images/LLLRLLRRLRLLRRRR.png)

| Quantity | Value |
|---|---:|
| First repeating position | 91,114,955 |
| Position and incoming heading | 91,114,956 |
| Full read/write event | 91,114,956 |
| Least period | 1,344 |
| Displacement (east, north) | (+6, -6) |

**Previously reported.** Volunteer 62,152 is the literal spelling. All three dated maps assign it to highway 3472. The atlas archived the physical trace in v1.30.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=62152&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L62153) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.30.0/data/sixteen/certificates.csv#L2136)

**Drawing and traversal.** 98 edges per shortest spatial repeat. The v1.30.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-224-sixteen-letter-drawings)

The propagation check holds at move 91,522,368 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLLRLLRRLRLLRRRR.csv) · [Onset window and numbered turns](../../data/sixteen/evidence.zip) · [Verification](../../METHODS.md#the-224-sixteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLLRLLRRLRLLRRRR/highway`, `LLLRLLRRLRLLRRRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLRLLRRLRLLRRRR` in the evidence tables.

`python3 tools/evidence.py LLLRLLRRLRLLRRRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLRLLRRLRLLRRRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLRLLRRLRLLRRRR 1344 6 -6 91114956
```
<!-- /claim-evidence -->
