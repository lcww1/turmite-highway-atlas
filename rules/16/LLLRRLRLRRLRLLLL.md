# LLLRRLRLRRLRLLLL

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLRRLRLRRLRLLLL) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/28770e76d29f2dd0a947.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLLRRLRLRRLRLLLL](../../images/LLLRRLRLRRLRLLLL.png)

| Quantity | Value |
|---|---:|
| First repeating position | 18,884,275 |
| Position and incoming heading | 18,884,276 |
| Full read/write event | 18,884,281 |
| Least period | 3,324 |
| Displacement (east, north) | (+6, +6) |

**Previously reported.** Volunteer 62,631 is the whole-word mirror. All three dated maps assign it to highway 2670. The atlas archived the physical trace in v1.30.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=62631&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L62632) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.30.0/data/sixteen/certificates.csv#L2195)

**Drawing and traversal.** 76 edges per shortest spatial repeat. The v1.30.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-224-sixteen-letter-drawings)

The propagation check holds at move 19,705,212 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLLRRLRLRRLRLLLL.csv) · [Onset window and numbered turns](../../data/sixteen/evidence.zip) · [Verification](../../METHODS.md#the-224-sixteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLLRRLRLRRLRLLLL/highway`, `LLLRRLRLRRLRLLLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLRRLRLRRLRLLLL` in the evidence tables.

`python3 tools/evidence.py LLLRRLRLRRLRLLLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLRRLRLRRLRLLLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLRRLRLRRLRLLLL 3324 6 6 18884281
```
<!-- /claim-evidence -->
