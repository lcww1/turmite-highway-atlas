# LRLLRRRLRRLLLLL

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLLRRRLRRLLLLL) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/6ef0bbe5b47691dfe5d9.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LRLLRRRLRRLLLLL](../../images/LRLLRRRLRRLLLLL.png)

| Quantity | Value |
|---|---:|
| First repeating position | 52,212,542 |
| Position and incoming heading | 52,212,543 |
| Full read/write event | 52,213,723 |
| Least period | 1,300 |
| Displacement (east, north) | (-6, -6) |

**Previously reported.** Volunteer 31,885 is the whole-word mirror. All three dated maps assign it to highway 1659. The atlas archived the physical trace in v1.27.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=31885&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L31886) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.27.0/data/fifteen/certificates.csv#L1128)

**Drawing and traversal.** 323 edges per shortest spatial repeat. The v1.27.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-154-fifteen-letter-drawings)

The propagation check holds at move 52,583,661 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LRLLRRRLRRLLLLL.csv) · [Onset window and numbered turns](../../data/fifteen/evidence.zip) · [Verification](../../METHODS.md#the-154-fifteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LRLLRRRLRRLLLLL/highway`, `LRLLRRRLRRLLLLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLLRRRLRRLLLLL` in the evidence tables.

`python3 tools/evidence.py LRLLRRRLRRLLLLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLLRRRLRRLLLLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLLRRRLRRLLLLL 1300 -6 -6 52213723
```
<!-- /claim-evidence -->
