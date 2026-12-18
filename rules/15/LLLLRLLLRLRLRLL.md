# LLLLRLLLRLRLRLL

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLLRLLLRLRLRLL) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/81ed83fb2c1d6e5fe416.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLLLRLLLRLRLRLL](../../images/LLLLRLLLRLRLRLL.png)

| Quantity | Value |
|---|---:|
| First repeating position | 175,926 |
| Position and incoming heading | 175,927 |
| Full read/write event | 176,246 |
| Least period | 340 |
| Displacement (east, north) | (-2, +2) |

**Previously reported.** Volunteer 27,375 is the whole-word mirror. All three dated maps assign it to highway 1461. The atlas archived the physical trace in v1.27.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=27375&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L27376) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.27.0/data/fifteen/certificates.csv#L957)

**Drawing and traversal.** 51 edges per shortest spatial repeat. The v1.27.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-154-fifteen-letter-drawings)

The propagation check holds at move 348,500 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLLLRLLLRLRLRLL.csv) · [Onset window and numbered turns](../../data/fifteen/evidence.zip) · [Verification](../../METHODS.md#the-154-fifteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLLLRLLLRLRLRLL/highway`, `LLLLRLLLRLRLRLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLLRLLLRLRLRLL` in the evidence tables.

`python3 tools/evidence.py LLLLRLLLRLRLRLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLLRLLLRLRLRLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLLRLLLRLRLRLL 340 -2 2 176246
```
<!-- /claim-evidence -->
