# LRLRRLRRLRRLLLLL

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLRRLRRLRRLLLLL) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/6bfa8ac9d594b0ec4b2e.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LRLRRLRRLRRLLLLL](../../images/LRLRRLRRLRRLLLLL.png)

| Quantity | Value |
|---|---:|
| First repeating position | 18,683 |
| Position and incoming heading | 18,684 |
| Full read/write event | 18,739 |
| Least period | 1,362 |
| Displacement (east, north) | (+9, -11) |

**Previously reported.** Volunteer 63,781 is the whole-word mirror. All three dated maps assign it to highway 2713. The atlas archived the physical trace in v1.30.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=63781&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L63782) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.30.0/data/sixteen/certificates.csv#L2138)

**Drawing and traversal.** 376 edges per shortest spatial repeat. The v1.30.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-224-sixteen-letter-drawings)

The propagation check holds at move 23,154 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LRLRRLRRLRRLLLLL.csv) · [Onset window and numbered turns](../../data/sixteen/evidence.zip) · [Verification](../../METHODS.md#the-224-sixteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LRLRRLRRLRRLLLLL/highway`, `LRLRRLRRLRRLLLLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLRRLRRLRRLLLLL` in the evidence tables.

`python3 tools/evidence.py LRLRRLRRLRRLLLLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLRRLRRLRRLLLLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLRRLRRLRRLLLLL 1362 9 -11 18739
```
<!-- /claim-evidence -->
