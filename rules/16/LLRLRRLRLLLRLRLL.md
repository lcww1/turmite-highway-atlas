# LLRLRRLRLLLRLRLL

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRLRRLRLLLRLRLL) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/0d4d01858e0c63023767.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLRLRRLRLLLRLRLL](../../images/LLRLRRLRLLLRLRLL.png)

| Quantity | Value |
|---|---:|
| First repeating position | 24,052,552 |
| Position and incoming heading | 24,052,553 |
| Full read/write event | 24,052,553 |
| Least period | 272 |
| Displacement (east, north) | (+2, +2) |

**Previously reported.** Volunteer 55,115 is the whole-word mirror. All three dated maps assign it to highway 1502. The atlas archived the physical trace in v1.30.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=55115&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L55116) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.30.0/data/sixteen/certificates.csv#L1637)

**Drawing and traversal.** 81 edges per shortest spatial repeat. The v1.30.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-224-sixteen-letter-drawings)

The propagation check holds at move 24,232,208 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLRLRRLRLLLRLRLL.csv) · [Onset window and numbered turns](../../data/sixteen/evidence.zip) · [Verification](../../METHODS.md#the-224-sixteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLRLRRLRLLLRLRLL/highway`, `LLRLRRLRLLLRLRLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRLRRLRLLLRLRLL` in the evidence tables.

`python3 tools/evidence.py LLRLRRLRLLLRLRLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRLRRLRLLLRLRLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRLRRLRLLLRLRLL 272 2 2 24052553
```
<!-- /claim-evidence -->
