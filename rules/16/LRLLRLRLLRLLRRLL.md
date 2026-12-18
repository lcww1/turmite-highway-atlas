# LRLLRLRLLRLLRRLL

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLLRLRLLRLLRRLL) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/831d07b69bfc4045ada4.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LRLLRLRLLRLLRRLL](../../images/LRLLRLRLLRLLRRLL.png)

| Quantity | Value |
|---|---:|
| First repeating position | 37,736,136 |
| Position and incoming heading | 37,736,137 |
| Full read/write event | 37,736,137 |
| Least period | 916 |
| Displacement (east, north) | (+6, -6) |

**Previously reported.** Volunteer 52,653 is the whole-word mirror. All three dated maps assign it to highway 2349. The atlas archived the physical trace in v1.30.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=52653&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L52654) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.30.0/data/sixteen/certificates.csv#L2073)

**Drawing and traversal.** 221 edges per shortest spatial repeat. The v1.30.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-224-sixteen-letter-drawings)

The propagation check holds at move 37,989,228 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LRLLRLRLLRLLRRLL.csv) · [Onset window and numbered turns](../../data/sixteen/evidence.zip) · [Verification](../../METHODS.md#the-224-sixteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LRLLRLRLLRLLRRLL/highway`, `LRLLRLRLLRLLRRLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLLRLRLLRLLRRLL` in the evidence tables.

`python3 tools/evidence.py LRLLRLRLLRLLRRLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLLRLRLLRLLRRLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLLRLRLLRLLRRLL 916 6 -6 37736137
```
<!-- /claim-evidence -->
