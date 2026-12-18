# LLLLLRRLLRRLRLL

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLLLRRLLRRLRLL) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/efa6ff46b8ed294583fa.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLLLLRRLLRRLRLL](../../images/LLLLLRRLLRRLRLL.png)

| Quantity | Value |
|---|---:|
| First repeating position | 997,415 |
| Position and incoming heading | 997,416 |
| Full read/write event | 997,420 |
| Least period | 326 |
| Displacement (east, north) | (-3, -3) |

**Previously reported.** Volunteer 27,039 is the whole-word mirror. All three dated maps assign it to highway 1448. The atlas archived the physical trace in v1.27.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=27039&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L27040) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.27.0/data/fifteen/certificates.csv#L946)

**Drawing and traversal.** 40 edges per shortest spatial repeat. The v1.27.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-154-fifteen-letter-drawings)

The propagation check holds at move 1,001,797 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLLLLRRLLRRLRLL.csv) · [Onset window and numbered turns](../../data/fifteen/evidence.zip) · [Verification](../../METHODS.md#the-154-fifteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLLLLRRLLRRLRLL/highway`, `LLLLLRRLLRRLRLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLLLRRLLRRLRLL` in the evidence tables.

`python3 tools/evidence.py LLLLLRRLLRRLRLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLLLRRLLRRLRLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLLLRRLLRRLRLL 326 -3 -3 997420
```
<!-- /claim-evidence -->
