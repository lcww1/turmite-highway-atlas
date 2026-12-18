# LLRLRRLLLRRLRLL

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRLRRLLLRRLRLL) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/ef2c6fab07bfe7570dff.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLRLRRLLLRRLRLL](../../images/LLRLRRLLLRRLRLL.png)

| Quantity | Value |
|---|---:|
| First repeating position | 281,883 |
| Position and incoming heading | 281,884 |
| Full read/write event | 281,884 |
| Least period | 516 |
| Displacement (east, north) | (-2, +2) |

**Previously reported.** Volunteer 27,083 is the whole-word mirror. All three dated maps assign it to highway 1452. The atlas archived the physical trace in v1.27.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=27083&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L27084) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.27.0/data/fifteen/certificates.csv#L1042)

**Drawing and traversal.** 140 edges per shortest spatial repeat. The v1.27.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-154-fifteen-letter-drawings)

The propagation check holds at move 528,900 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLRLRRLLLRRLRLL.csv) · [Onset window and numbered turns](../../data/fifteen/evidence.zip) · [Verification](../../METHODS.md#the-154-fifteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLRLRRLLLRRLRLL/highway`, `LLRLRRLLLRRLRLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRLRRLLLRRLRLL` in the evidence tables.

`python3 tools/evidence.py LLRLRRLLLRRLRLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRLRRLLLRRLRLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRLRRLLLRRLRLL 516 -2 2 281884
```
<!-- /claim-evidence -->
