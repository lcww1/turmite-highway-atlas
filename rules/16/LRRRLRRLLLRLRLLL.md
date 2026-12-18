# LRRRLRRLLLRLRLLL

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRRRLRRLLLRLRLLL) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/0d5925a91c5d737d0c84.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LRRRLRRLLLRLRLLL](../../images/LRRRLRRLLLRLRLLL.png)

| Quantity | Value |
|---|---:|
| First repeating position | 785,450 |
| Position and incoming heading | 785,451 |
| Full read/write event | 785,451 |
| Least period | 1,730 |
| Displacement (east, north) | (+9, +9) |

**Previously reported.** Volunteer 60,305 is the whole-word mirror. All three dated maps assign it to highway 2592. The atlas archived the physical trace in v1.30.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=60305&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L60306) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.30.0/data/sixteen/certificates.csv#L2157)

**Drawing and traversal.** 348 edges per shortest spatial repeat. The v1.30.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-224-sixteen-letter-drawings)

The propagation check holds at move 838,281 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LRRRLRRLLLRLRLLL.csv) · [Onset window and numbered turns](../../data/sixteen/evidence.zip) · [Verification](../../METHODS.md#the-224-sixteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LRRRLRRLLLRLRLLL/highway`, `LRRRLRRLLLRLRLLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRRRLRRLLLRLRLLL` in the evidence tables.

`python3 tools/evidence.py LRRRLRRLLLRLRLLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRRRLRRLLLRLRLLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRRRLRRLLLRLRLLL 1730 9 9 785451
```
<!-- /claim-evidence -->
