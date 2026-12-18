# LRRRLRRLRRLLRLL

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRRRLRRLRRLLRLL) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/92feea7a1181131b7a15.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LRRRLRRLRRLLRLL](../../images/LRRRLRRLRRLLRLL.png)

| Quantity | Value |
|---|---:|
| First repeating position | 21,683,575 |
| Position and incoming heading | 21,683,576 |
| Full read/write event | 21,683,576 |
| Least period | 566 |
| Displacement (east, north) | (+5, -5) |

**Previously reported.** Volunteer 27,793 is the whole-word mirror. All three dated maps assign it to highway 1482. The atlas archived the physical trace in v1.27.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=27793&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L27794) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.27.0/data/fifteen/certificates.csv#L1053)

**Drawing and traversal.** 106 edges per shortest spatial repeat. The v1.27.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-154-fifteen-letter-drawings)

The propagation check holds at move 21,850,827 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LRRRLRRLRRLLRLL.csv) · [Onset window and numbered turns](../../data/fifteen/evidence.zip) · [Verification](../../METHODS.md#the-154-fifteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LRRRLRRLRRLLRLL/highway`, `LRRRLRRLRRLLRLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRRRLRRLRRLLRLL` in the evidence tables.

`python3 tools/evidence.py LRRRLRRLRRLLRLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRRRLRRLRRLLRLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRRRLRRLRRLLRLL 566 5 -5 21683576
```
<!-- /claim-evidence -->
