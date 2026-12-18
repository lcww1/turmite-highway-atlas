# LLRRRLRLLLLRLLL

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRRRLRLLLLRLLL) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/e40b6063db61c1784fd1.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLRRRLRLLLLRLLL](../../images/LLRRRLRLLLLRLLL.png)

| Quantity | Value |
|---|---:|
| First repeating position | 587,573 |
| Position and incoming heading | 587,574 |
| Full read/write event | 587,576 |
| Least period | 1,880 |
| Displacement (east, north) | (-10, +10) |

**Previously reported.** Volunteer 30,627 is the whole-word mirror. All three dated maps assign it to highway 1599. The atlas archived the physical trace in v1.27.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=30627&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L30628) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.27.0/data/fifteen/certificates.csv#L1144)

**Drawing and traversal.** 294 edges per shortest spatial repeat. The v1.27.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-154-fifteen-letter-drawings)

The propagation check holds at move 868,184 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLRRRLRLLLLRLLL.csv) · [Onset window and numbered turns](../../data/fifteen/evidence.zip) · [Verification](../../METHODS.md#the-154-fifteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLRRRLRLLLLRLLL/highway`, `LLRRRLRLLLLRLLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRRRLRLLLLRLLL` in the evidence tables.

`python3 tools/evidence.py LLRRRLRLLLLRLLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRRRLRLLLLRLLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRRRLRLLLLRLLL 1880 -10 10 587576
```
<!-- /claim-evidence -->
