# LLLRLLRLRRLRLRLL

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLRLLRLRRLRLRLL) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/ae8cc85c0660b8cb8365.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLLRLLRLRRLRLRLL](../../images/LLLRLLRLRRLRLRLL.png)

| Quantity | Value |
|---|---:|
| First repeating position | 558,917 |
| Position and incoming heading | 558,918 |
| Full read/write event | 558,922 |
| Least period | 748 |
| Displacement (east, north) | (-4, +6) |

**Previously reported.** Volunteer 54,455 is the whole-word mirror. All three dated maps assign it to highway 2402. The atlas archived the physical trace in v1.30.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=54455&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L54456) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.30.0/data/sixteen/certificates.csv#L2044)

**Drawing and traversal.** 130 edges per shortest spatial repeat. The v1.30.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-224-sixteen-letter-drawings)

The propagation check holds at move 639,041 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLLRLLRLRRLRLRLL.csv) · [Onset window and numbered turns](../../data/sixteen/evidence.zip) · [Verification](../../METHODS.md#the-224-sixteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLLRLLRLRRLRLRLL/highway`, `LLLRLLRLRRLRLRLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLRLLRLRRLRLRLL` in the evidence tables.

`python3 tools/evidence.py LLLRLLRLRRLRLRLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLRLLRLRRLRLRLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLRLLRLRRLRLRLL 748 -4 6 558922
```
<!-- /claim-evidence -->
