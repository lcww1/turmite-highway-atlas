# LLLLLLRLRRLLRRLL

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLLLLRLRRLLRRLL) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/08be7819ff361ee04b69.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLLLLLRLRRLLRRLL](../../images/LLLLLLRLRRLLRRLL.png)

| Quantity | Value |
|---|---:|
| First repeating position | 7,645,644 |
| Position and incoming heading | 7,645,645 |
| Full read/write event | 7,645,649 |
| Least period | 320 |
| Displacement (east, north) | (-2, +2) |

**Previously reported.** Volunteer 52,415 is the whole-word mirror. All three dated maps assign it to highway 2344. The atlas archived the physical trace in v1.30.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=52415&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L52416) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.30.0/data/sixteen/certificates.csv#L1750)

**Drawing and traversal.** 38 edges per shortest spatial repeat. The v1.30.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-224-sixteen-letter-drawings)

The propagation check holds at move 7,864,640 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLLLLLRLRRLLRRLL.csv) · [Onset window and numbered turns](../../data/sixteen/evidence.zip) · [Verification](../../METHODS.md#the-224-sixteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLLLLLRLRRLLRRLL/highway`, `LLLLLLRLRRLLRRLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLLLLRLRRLLRRLL` in the evidence tables.

`python3 tools/evidence.py LLLLLLRLRRLLRRLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLLLLRLRRLLRRLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLLLLRLRRLLRRLL 320 -2 2 7645649
```
<!-- /claim-evidence -->
