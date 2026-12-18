# LLRLRLRRLLLLLRLL

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRLRLRRLLLLLRLL) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/e20b6025e75dc9cc5dc3.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLRLRLRRLLLLLRLL](../../images/LLRLRLRRLLLLLRLL.png)

| Quantity | Value |
|---|---:|
| First repeating position | 1,462,770 |
| Position and incoming heading | 1,462,771 |
| Full read/write event | 1,462,771 |
| Least period | 308 |
| Displacement (east, north) | (+2, +2) |

**Previously reported.** Volunteer 57,131 is the whole-word mirror. All three dated maps assign it to highway 2481. The atlas archived the physical trace in v1.30.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=57131&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L57132) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.30.0/data/sixteen/certificates.csv#L1727)

**Drawing and traversal.** 94 edges per shortest spatial repeat. The v1.30.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-224-sixteen-letter-drawings)

The propagation check holds at move 1,577,268 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLRLRLRRLLLLLRLL.csv) · [Onset window and numbered turns](../../data/sixteen/evidence.zip) · [Verification](../../METHODS.md#the-224-sixteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLRLRLRRLLLLLRLL/highway`, `LLRLRLRRLLLLLRLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRLRLRRLLLLLRLL` in the evidence tables.

`python3 tools/evidence.py LLRLRLRRLLLLLRLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRLRLRRLLLLLRLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRLRLRRLLLLLRLL 308 2 2 1462771
```
<!-- /claim-evidence -->
