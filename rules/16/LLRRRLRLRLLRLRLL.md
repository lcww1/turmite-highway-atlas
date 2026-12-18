# LLRRRLRLRLLRLRLL

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRRRLRLRLLRLRLL) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/0c62aa1d8248b79f5413.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLRRRLRLRLLRLRLL](../../images/LLRRRLRLRLLRLRLL.png)

| Quantity | Value |
|---|---:|
| First repeating position | 3,595,333 |
| Position and incoming heading | 3,595,334 |
| Full read/write event | 3,595,334 |
| Least period | 1,962 |
| Displacement (east, north) | (-5, -9) |

**Previously reported.** Volunteer 54,947 is the whole-word mirror. All three dated maps assign it to highway 2420. The atlas archived the physical trace in v1.30.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=54947&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L54948) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.30.0/data/sixteen/certificates.csv#L2162)

**Drawing and traversal.** 289 edges per shortest spatial repeat. The v1.30.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-224-sixteen-letter-drawings)

The propagation check holds at move 3,629,482 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLRRRLRLRLLRLRLL.csv) · [Onset window and numbered turns](../../data/sixteen/evidence.zip) · [Verification](../../METHODS.md#the-224-sixteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLRRRLRLRLLRLRLL/highway`, `LLRRRLRLRLLRLRLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRRRLRLRLLRLRLL` in the evidence tables.

`python3 tools/evidence.py LLRRRLRLRLLRLRLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRRRLRLRLLRLRLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRRRLRLRLLRLRLL 1962 -5 -9 3595334
```
<!-- /claim-evidence -->
