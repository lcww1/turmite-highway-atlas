# LLLRRLRLLRRLR

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLRRLRLLRRLR) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/6b428ae6f2f5f15261af.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLLRRLRLLRRLR](../../images/LLLRRLRLLRRLR.png)

| Quantity | Value |
|---|---:|
| First repeating position | 46,105,023 |
| Position and incoming heading | 46,105,024 |
| Full read/write event | 46,105,026 |
| Least period | 920 |
| Displacement (east, north) | (-6, -6) |

**Previously reported.** Volunteer 5,720 is the literal spelling. All three dated maps assign it to highway 450. The atlas archived the physical trace in v1.21.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=5720&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L5721) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.21.0/data/thirteen/certificates.csv#L290)

**Drawing and traversal.** 124 edges per shortest spatial repeat. The v1.21.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-72-thirteen-letter-drawings)

The propagation check holds at move 46,319,756 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLLRRLRLLRRLR.csv) · [Onset window and numbered turns](../../data/thirteen/evidence.zip) · [Verification](../../METHODS.md#the-72-thirteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLLRRLRLLRRLR/highway`, `LLLRRLRLLRRLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLRRLRLLRRLR` in the evidence tables.

`python3 tools/evidence.py LLLRRLRLLRRLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLRRLRLLRRLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLRRLRLLRRLR 920 -6 -6 46105026
```
<!-- /claim-evidence -->
