# LRLRRLRLRLRRLLLL

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLRRLRLRLRRLLLL) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/20c8e4f70a2c30cd615b.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LRLRRLRLRLRRLLLL](../../images/LRLRRLRLRLRRLLLL.png)

| Quantity | Value |
|---|---:|
| First repeating position | 23,961 |
| Position and incoming heading | 23,962 |
| Full read/write event | 23,964 |
| Least period | 272 |
| Displacement (east, north) | (-2, -2) |

**Previously reported.** Volunteer 62,117 is the whole-word mirror. All three dated maps assign it to highway 2649. The atlas archived the physical trace in v1.30.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=62117&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L62118) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.30.0/data/sixteen/certificates.csv#L1641)

**Drawing and traversal.** 62 edges per shortest spatial repeat. The v1.30.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-224-sixteen-letter-drawings)

The propagation check holds at move 35,088 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LRLRRLRLRLRRLLLL.csv) · [Onset window and numbered turns](../../data/sixteen/evidence.zip) · [Verification](../../METHODS.md#the-224-sixteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LRLRRLRLRLRRLLLL/highway`, `LRLRRLRLRLRRLLLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLRRLRLRLRRLLLL` in the evidence tables.

`python3 tools/evidence.py LRLRRLRLRLRRLLLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLRRLRLRLRRLLLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLRRLRLRLRRLLLL 272 -2 -2 23964
```
<!-- /claim-evidence -->
