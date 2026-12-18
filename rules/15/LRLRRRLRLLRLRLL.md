# LRLRRRLRLLRLRLL

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLRRRLRLLRLRLL) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/d08833ea20ec9a394d7e.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LRLRRRLRLLRLRLL](../../images/LRLRRRLRLLRLRLL.png)

| Quantity | Value |
|---|---:|
| First repeating position | 67,809,001 |
| Position and incoming heading | 67,809,002 |
| Full read/write event | 67,809,006 |
| Least period | 216 |
| Displacement (east, north) | (-2, +2) |

**Previously reported.** Volunteer 27,461 is the whole-word mirror. All three dated maps assign it to highway 1475. The atlas archived the physical trace in v1.27.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=27461&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L27462) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.27.0/data/fifteen/certificates.csv#L731)

**Drawing and traversal.** 52 edges per shortest spatial repeat. The v1.27.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-154-fifteen-letter-drawings)

The propagation check holds at move 67,903,704 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LRLRRRLRLLRLRLL.csv) · [Onset window and numbered turns](../../data/fifteen/evidence.zip) · [Verification](../../METHODS.md#the-154-fifteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LRLRRRLRLLRLRLL/highway`, `LRLRRRLRLLRLRLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLRRRLRLLRLRLL` in the evidence tables.

`python3 tools/evidence.py LRLRRRLRLLRLRLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLRRRLRLLRLRLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLRRRLRLLRLRLL 216 -2 2 67809006
```
<!-- /claim-evidence -->
