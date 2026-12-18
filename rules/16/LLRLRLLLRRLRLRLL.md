# LLRLRLLLRRLRLRLL

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRLRLLLRRLRLRLL) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/f0c3d7aacfb284cc8794.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLRLRLLLRRLRLRLL](../../images/LLRLRLLLRRLRLRLL.png)

| Quantity | Value |
|---|---:|
| First repeating position | 31,185,475 |
| Position and incoming heading | 31,185,476 |
| Full read/write event | 31,185,477 |
| Least period | 5,268 |
| Displacement (east, north) | (+26, -26) |

**Previously reported.** Volunteer 54,507 is the whole-word mirror. All three dated maps assign it to highway 2414. The atlas archived the physical trace in v1.30.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=54507&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L54508) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.30.0/data/sixteen/certificates.csv#L2204)

**Drawing and traversal.** 1,184 edges per shortest spatial repeat. The v1.30.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-224-sixteen-letter-drawings)

The propagation check holds at move 31,386,316 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLRLRLLLRRLRLRLL.csv) · [Onset window and numbered turns](../../data/sixteen/evidence.zip) · [Verification](../../METHODS.md#the-224-sixteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLRLRLLLRRLRLRLL/highway`, `LLRLRLLLRRLRLRLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRLRLLLRRLRLRLL` in the evidence tables.

`python3 tools/evidence.py LLRLRLLLRRLRLRLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRLRLLLRRLRLRLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRLRLLLRRLRLRLL 5268 26 -26 31185477
```
<!-- /claim-evidence -->
