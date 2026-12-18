# LLRLRLLRRLLLLLL

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRLRLLRRLLLLLL) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/362edab1ca0d9f52a1fa.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLRLRLLRRLLLLLL](../../images/LLRLRLLRRLLLLLL.png)

| Quantity | Value |
|---|---:|
| First repeating position | 17,641 |
| Position and incoming heading | 17,642 |
| Full read/write event | 17,642 |
| Least period | 676 |
| Displacement (east, north) | (-2, +2) |

**Previously reported.** Volunteer 32,363 is the whole-word mirror. All three dated maps assign it to highway 57908. The atlas archived the physical trace in v1.27.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=32363&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L32364) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.27.0/data/fifteen/certificates.csv#L1072)

**Drawing and traversal.** 140 edges per shortest spatial repeat. The v1.27.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-154-fifteen-letter-drawings)

The propagation check holds at move 22,308 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLRLRLLRRLLLLLL.csv) · [Onset window and numbered turns](../../data/fifteen/evidence.zip) · [Verification](../../METHODS.md#the-154-fifteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLRLRLLRRLLLLLL/highway`, `LLRLRLLRRLLLLLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRLRLLRRLLLLLL` in the evidence tables.

`python3 tools/evidence.py LLRLRLLRRLLLLLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRLRLLRRLLLLLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRLRLLRRLLLLLL 676 -2 2 17642
```
<!-- /claim-evidence -->
