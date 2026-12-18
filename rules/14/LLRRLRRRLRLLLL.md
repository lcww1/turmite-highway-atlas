# LLRRLRRRLRLLLL

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRRLRRRLRLLLL) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/ad720a8bd7a6d6cbb013.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLRRLRRRLRLLLL](../../images/LLRRLRRRLRLLLL.png)

| Quantity | Value |
|---|---:|
| First repeating position | 78,932 |
| Position and incoming heading | 78,933 |
| Full read/write event | 78,934 |
| Least period | 1,896 |
| Displacement (east, north) | (-12, +0) |

**Previously reported.** Volunteer 15,635 is the whole-word mirror. All three dated maps assign it to highway 951. The atlas archived the physical trace in v1.24.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=15635&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L15636) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.24.0/data/fourteen/certificates.csv#L603)

**Drawing and traversal.** 357 edges per shortest spatial repeat. The v1.24.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-111-fourteen-letter-drawings)

The propagation check holds at move 123,240 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLRRLRRRLRLLLL.csv) · [Onset window and numbered turns](../../data/fourteen/evidence.zip) · [Verification](../../METHODS.md#the-111-fourteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLRRLRRRLRLLLL/highway`, `LLRRLRRRLRLLLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRRLRRRLRLLLL` in the evidence tables.

`python3 tools/evidence.py LLRRLRRRLRLLLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRRLRRRLRLLLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRRLRRRLRLLLL 1896 -12 0 78934
```
<!-- /claim-evidence -->
