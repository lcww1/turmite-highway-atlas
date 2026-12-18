# LLLRLRRRRLRLLLL

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLRLRRRRLRLLLL) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/8eb1639692e6c096a029.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLLRLRRRRLRLLLL](../../images/LLLRLRRRRLRLLLL.png)

| Quantity | Value |
|---|---:|
| First repeating position | 89,217,144 |
| Position and incoming heading | 89,217,145 |
| Full read/write event | 89,217,146 |
| Least period | 1,268 |
| Displacement (east, north) | (-6, +6) |

**Previously reported.** Volunteer 31,255 is the whole-word mirror. All three dated maps assign it to highway 1634. The atlas archived the physical trace in v1.27.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=31255&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L31256) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.27.0/data/fifteen/certificates.csv#L1126)

**Drawing and traversal.** 231 edges per shortest spatial repeat. The v1.27.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-154-fifteen-letter-drawings)

The propagation check holds at move 89,376,534 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLLRLRRRRLRLLLL.csv) · [Onset window and numbered turns](../../data/fifteen/evidence.zip) · [Verification](../../METHODS.md#the-154-fifteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLLRLRRRRLRLLLL/highway`, `LLLRLRRRRLRLLLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLRLRRRRLRLLLL` in the evidence tables.

`python3 tools/evidence.py LLLRLRRRRLRLLLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLRLRRRRLRLLLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLRLRRRRLRLLLL 1268 -6 6 89217146
```
<!-- /claim-evidence -->
