# LLLRLLRLRRRLLLL

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLRLLRLRRRLLLL) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/3de995cc0e6e2d49c10e.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLLRLLRLRRRLLLL](../../images/LLLRLLRLRRRLLLL.png)

| Quantity | Value |
|---|---:|
| First repeating position | 128,337 |
| Position and incoming heading | 128,338 |
| Full read/write event | 128,338 |
| Least period | 4,604 |
| Displacement (east, north) | (+24, +12) |

**Previously reported.** Volunteer 30,903 is the whole-word mirror. All three dated maps assign it to highway 1611. The atlas archived the physical trace in v1.27.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=30903&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L30904) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.27.0/data/fifteen/certificates.csv#L1162)

**Drawing and traversal.** 895 edges per shortest spatial repeat. The v1.27.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-154-fifteen-letter-drawings)

The propagation check holds at move 151,932 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLLRLLRLRRRLLLL.csv) · [Onset window and numbered turns](../../data/fifteen/evidence.zip) · [Verification](../../METHODS.md#the-154-fifteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLLRLLRLRRRLLLL/highway`, `LLLRLLRLRRRLLLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLRLLRLRRRLLLL` in the evidence tables.

`python3 tools/evidence.py LLLRLLRLRRRLLLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLRLLRLRRRLLLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLRLLRLRRRLLLL 4604 24 12 128338
```
<!-- /claim-evidence -->
