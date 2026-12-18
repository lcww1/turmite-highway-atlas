# LLRLRLLLLRLLLLLL

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRLRLLLLRLLLLLL) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/81f69c3a6c8053a35e92.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLRLRLLLLRLLLLLL](../../images/LLRLRLLLLRLLLLLL.png)

| Quantity | Value |
|---|---:|
| First repeating position | 815,682 |
| Position and incoming heading | 815,683 |
| Full read/write event | 815,688 |
| Least period | 444 |
| Displacement (east, north) | (-2, +2) |

**Previously reported.** Volunteer 65,003 is the whole-word mirror. All three dated maps assign it to highway 2747. The atlas archived the physical trace in v1.30.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=65003&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L65004) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.30.0/data/sixteen/certificates.csv#L1921)

**Drawing and traversal.** 90 edges per shortest spatial repeat. The v1.30.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-224-sixteen-letter-drawings)

The propagation check holds at move 909,756 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLRLRLLLLRLLLLLL.csv) · [Onset window and numbered turns](../../data/sixteen/evidence.zip) · [Verification](../../METHODS.md#the-224-sixteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLRLRLLLLRLLLLLL/highway`, `LLRLRLLLLRLLLLLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRLRLLLLRLLLLLL` in the evidence tables.

`python3 tools/evidence.py LLRLRLLLLRLLLLLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRLRLLLLRLLLLLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRLRLLLLRLLLLLL 444 -2 2 815688
```
<!-- /claim-evidence -->
