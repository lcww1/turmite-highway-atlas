# LLRLRRLRLLLLLLL

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRLRRLRLLLLLLL) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/89336f56992c49783f31.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLRLRRLRLLLLLLL](../../images/LLRLRRLRLLLLLLL.png)

| Quantity | Value |
|---|---:|
| First repeating position | 289,211 |
| Position and incoming heading | 289,212 |
| Full read/write event | 289,212 |
| Least period | 360 |
| Displacement (east, north) | (+2, -2) |

**Previously reported.** Volunteer 32,587 is the whole-word mirror. All three dated maps assign it to highway 1681. The atlas archived the physical trace in v1.27.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=32587&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L32588) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.27.0/data/fifteen/certificates.csv#L973)

**Drawing and traversal.** 96 edges per shortest spatial repeat. The v1.27.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-154-fifteen-letter-drawings)

The propagation check holds at move 369,000 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLRLRRLRLLLLLLL.csv) · [Onset window and numbered turns](../../data/fifteen/evidence.zip) · [Verification](../../METHODS.md#the-154-fifteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLRLRRLRLLLLLLL/highway`, `LLRLRRLRLLLLLLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRLRRLRLLLLLLL` in the evidence tables.

`python3 tools/evidence.py LLRLRRLRLLLLLLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRLRRLRLLLLLLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRLRRLRLLLLLLL 360 2 -2 289212
```
<!-- /claim-evidence -->
