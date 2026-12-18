# LRLRLRRLLLRLRRLL

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLRLRRLLLRLRRLL) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/185043facce6396137fb.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LRLRLRRLLLRLRRLL](../../images/LRLRLRRLLLRLRRLL.png)

| Quantity | Value |
|---|---:|
| First repeating position | 167,092 |
| Position and incoming heading | 167,093 |
| Full read/write event | 167,093 |
| Least period | 560 |
| Displacement (east, north) | (-8, +0) |

**Previously reported.** Volunteer 52,117 is the whole-word mirror. All three dated maps assign it to highway 2338. The atlas archived the physical trace in v1.30.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=52117&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L52118) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.30.0/data/sixteen/certificates.csv#L1984)

**Drawing and traversal.** 150 edges per shortest spatial repeat. The v1.30.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-224-sixteen-letter-drawings)

The propagation check holds at move 287,280 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LRLRLRRLLLRLRRLL.csv) · [Onset window and numbered turns](../../data/sixteen/evidence.zip) · [Verification](../../METHODS.md#the-224-sixteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LRLRLRRLLLRLRRLL/highway`, `LRLRLRRLLLRLRRLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLRLRRLLLRLRRLL` in the evidence tables.

`python3 tools/evidence.py LRLRLRRLLLRLRRLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLRLRRLLLRLRRLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLRLRRLLLRLRRLL 560 -8 0 167093
```
<!-- /claim-evidence -->
