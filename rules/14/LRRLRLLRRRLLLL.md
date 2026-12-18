# LRRLRLLRRRLLLL

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRRLRLLRRRLLLL) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/ea8d9adb97642131f96c.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LRRLRLLRRRLLLL](../../images/LRRLRLLRRRLLLL.png)

| Quantity | Value |
|---|---:|
| First repeating position | 9,343,683 |
| Position and incoming heading | 9,343,684 |
| Full read/write event | 9,343,699 |
| Least period | 236 |
| Displacement (east, north) | (-2, +2) |

**Previously reported.** Volunteer 15,465 is the whole-word mirror. All three dated maps assign it to highway 942. The atlas archived the physical trace in v1.24.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=15465&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L15466) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.24.0/data/fourteen/certificates.csv#L416)

**Drawing and traversal.** 64 edges per shortest spatial repeat. The earlier replay of LRRLRLLRRR matches the drawing with a different order. [Comparison source](https://github.com/lcww1/turmite-highway-atlas/blob/v1.24.0/data/ten/certificates.csv#L5) [Evidence and scope](../../SOURCES.md#the-111-fourteen-letter-drawings)

The propagation check holds at move 9,425,132 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LRRLRLLRRRLLLL.csv) · [Onset window and numbered turns](../../data/fourteen/evidence.zip) · [Verification](../../METHODS.md#the-111-fourteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LRRLRLLRRRLLLL/highway`, `LRRLRLLRRRLLLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRRLRLLRRRLLLL` in the evidence tables.

`python3 tools/evidence.py LRRLRLLRRRLLLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRRLRLLRRRLLLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRRLRLLRRRLLLL 236 -2 2 9343699
```
<!-- /claim-evidence -->
