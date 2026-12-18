# LRRLLLRLRRLRRRLL

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRRLLLRLRRLRRRLL) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/bd1da3cac879097e8d3b.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LRRLLLRLRRLRRRLL](../../images/LRRLLLRLRRLRRRLL.png)

| Quantity | Value |
|---|---:|
| First repeating position | 15,641,877 |
| Position and incoming heading | 15,641,878 |
| Full read/write event | 15,641,884 |
| Least period | 270 |
| Displacement (east, north) | (+3, -3) |

**Previously reported.** Volunteer 50,361 is the whole-word mirror. All three dated maps assign it to highway 2285. The atlas archived the physical trace in v1.30.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=50361&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L50362) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.30.0/data/sixteen/certificates.csv#L1627)

**Drawing and traversal.** 64 edges per shortest spatial repeat. The v1.30.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-224-sixteen-letter-drawings)

The propagation check holds at move 15,759,630 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LRRLLLRLRRLRRRLL.csv) · [Onset window and numbered turns](../../data/sixteen/evidence.zip) · [Verification](../../METHODS.md#the-224-sixteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LRRLLLRLRRLRRRLL/highway`, `LRRLLLRLRRLRRRLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRRLLLRLRRLRRRLL` in the evidence tables.

`python3 tools/evidence.py LRRLLLRLRRLRRRLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRRLLLRLRRLRRRLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRRLLLRLRRLRRRLL 270 3 -3 15641884
```
<!-- /claim-evidence -->
