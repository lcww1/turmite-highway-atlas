# LRLLRRLRLRLRRRLL

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLLRRLRLRLRRRLL) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/4085426ced238ef7c0ab.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LRLLRRLRLRLRRRLL](../../images/LRLLRRLRLRLRRRLL.png)

| Quantity | Value |
|---|---:|
| First repeating position | 26,854,006 |
| Position and incoming heading | 26,854,007 |
| Full read/write event | 26,854,107 |
| Least period | 3,984 |
| Displacement (east, north) | (+18, +18) |

**Previously reported.** Volunteer 50,509 is the whole-word mirror. All three dated maps assign it to highway 2291. The atlas archived the physical trace in v1.30.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=50509&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L50510) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.30.0/data/sixteen/certificates.csv#L2198)

**Drawing and traversal.** 924 edges per shortest spatial repeat. The v1.30.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-224-sixteen-letter-drawings)

The propagation check holds at move 27,258,046 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LRLLRRLRLRLRRRLL.csv) · [Onset window and numbered turns](../../data/sixteen/evidence.zip) · [Verification](../../METHODS.md#the-224-sixteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LRLLRRLRLRLRRRLL/highway`, `LRLLRRLRLRLRRRLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLLRRLRLRLRRRLL` in the evidence tables.

`python3 tools/evidence.py LRLLRRLRLRLRRRLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLLRRLRLRLRRRLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLLRRLRLRLRRRLL 3984 18 18 26854107
```
<!-- /claim-evidence -->
