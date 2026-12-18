# LLRLRLRRLRRRRLL

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRLRLRRLRRRRLL) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/94a3513bd32c1dbec3e1.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLRLRLRRLRRRRLL](../../images/LLRLRLRRLRRRRLL.png)

| Quantity | Value |
|---|---:|
| First repeating position | 43,465,554 |
| Position and incoming heading | 43,465,555 |
| Full read/write event | 43,465,563 |
| Least period | 218 |
| Displacement (east, north) | (-1, +3) |

**Previously reported.** Volunteer 24,875 is the whole-word mirror. All three dated maps assign it to highway 1348. The atlas archived the physical trace in v1.27.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=24875&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L24876) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.27.0/data/fifteen/certificates.csv#L735)

**Drawing and traversal.** 37 edges per shortest spatial repeat. The v1.27.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-154-fifteen-letter-drawings)

The propagation check holds at move 43,530,361 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLRLRLRRLRRRRLL.csv) · [Onset window and numbered turns](../../data/fifteen/evidence.zip) · [Verification](../../METHODS.md#the-154-fifteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLRLRLRRLRRRRLL/highway`, `LLRLRLRRLRRRRLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRLRLRRLRRRRLL` in the evidence tables.

`python3 tools/evidence.py LLRLRLRRLRRRRLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRLRLRRLRRRRLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRLRLRRLRRRRLL 218 -1 3 43465563
```
<!-- /claim-evidence -->
