# LLRLRRLLLLLRLL

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRLRRLLLLLRLL) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/0421f68e69d893c18dbc.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLRLRRLLLLLRLL](../../images/LLRLRRLLLLLRLL.png)

| Quantity | Value |
|---|---:|
| First repeating position | 405,177 |
| Position and incoming heading | 405,178 |
| Full read/write event | 405,178 |
| Least period | 388 |
| Displacement (east, north) | (-2, +2) |

**Previously reported.** Volunteer 14,283 is the whole-word mirror. All three dated maps assign it to highway 879. The atlas archived the physical trace in v1.24.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=14283&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L14284) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.24.0/data/fourteen/certificates.csv#L520)

**Drawing and traversal.** 108 edges per shortest spatial repeat. The v1.24.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-111-fourteen-letter-drawings)

The propagation check holds at move 795,012 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLRLRRLLLLLRLL.csv) · [Onset window and numbered turns](../../data/fourteen/evidence.zip) · [Verification](../../METHODS.md#the-111-fourteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLRLRRLLLLLRLL/highway`, `LLRLRRLLLLLRLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRLRRLLLLLRLL` in the evidence tables.

`python3 tools/evidence.py LLRLRRLLLLLRLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRLRRLLLLLRLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRLRRLLLLLRLL 388 -2 2 405178
```
<!-- /claim-evidence -->
