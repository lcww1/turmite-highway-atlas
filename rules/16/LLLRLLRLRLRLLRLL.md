# LLLRLLRLRLRLLRLL

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLRLLRLRLRLLRLL) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/3a6fedaa64d9ce5cb03d.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLLRLLRLRLRLLRLL](../../images/LLLRLLRLRLRLLRLL.png)

| Quantity | Value |
|---|---:|
| First repeating position | 40,217,779 |
| Position and incoming heading | 40,217,780 |
| Full read/write event | 40,217,912 |
| Least period | 434 |
| Displacement (east, north) | (-1, -5) |

**Previously reported.** Volunteer 55,991 is the whole-word mirror. All three dated maps assign it to highway 2450. The atlas archived the physical trace in v1.30.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=55991&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L55992) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.30.0/data/sixteen/certificates.csv#L1912)

**Drawing and traversal.** 87 edges per shortest spatial repeat. The v1.30.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-224-sixteen-letter-drawings)

The propagation check holds at move 40,219,992 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLLRLLRLRLRLLRLL.csv) · [Onset window and numbered turns](../../data/sixteen/evidence.zip) · [Verification](../../METHODS.md#the-224-sixteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLLRLLRLRLRLLRLL/highway`, `LLLRLLRLRLRLLRLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLRLLRLRLRLLRLL` in the evidence tables.

`python3 tools/evidence.py LLLRLLRLRLRLLRLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLRLLRLRLRLLRLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLRLLRLRLRLLRLL 434 -1 -5 40217912
```
<!-- /claim-evidence -->
