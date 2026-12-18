# LLRLRLLRRLLLLLLL

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRLRLLRRLLLLLLL) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/40bd23e31389b9c43bad.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLRLRLLRRLLLLLLL](../../images/LLRLRLLRRLLLLLLL.png)

| Quantity | Value |
|---|---:|
| First repeating position | 46,905,361 |
| Position and incoming heading | 46,905,362 |
| Full read/write event | 46,905,430 |
| Least period | 392 |
| Displacement (east, north) | (-2, +2) |

**Previously reported.** Volunteer 65,131 is the whole-word mirror. All three dated maps assign it to highway 2757. The atlas archived the physical trace in v1.30.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=65131&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L65132) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.30.0/data/sixteen/certificates.csv#L1860)

**Drawing and traversal.** 88 edges per shortest spatial repeat. The v1.30.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-224-sixteen-letter-drawings)

The propagation check holds at move 46,965,128 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLRLRLLRRLLLLLLL.csv) · [Onset window and numbered turns](../../data/sixteen/evidence.zip) · [Verification](../../METHODS.md#the-224-sixteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLRLRLLRRLLLLLLL/highway`, `LLRLRLLRRLLLLLLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRLRLLRRLLLLLLL` in the evidence tables.

`python3 tools/evidence.py LLRLRLLRRLLLLLLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRLRLLRRLLLLLLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRLRLLRRLLLLLLL 392 -2 2 46905430
```
<!-- /claim-evidence -->
