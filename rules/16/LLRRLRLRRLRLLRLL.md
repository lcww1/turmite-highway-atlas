# LLRRLRLRRLRLLRLL

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRRLRLRRLRLLRLL) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/3602b34cec3ae364eed5.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLRRLRLRRLRLLRLL](../../images/LLRRLRLRRLRLLRLL.png)

| Quantity | Value |
|---|---:|
| First repeating position | 5,595,568 |
| Position and incoming heading | 5,595,569 |
| Full read/write event | 5,595,569 |
| Least period | 1,066 |
| Displacement (east, north) | (-9, -9) |

**Previously reported.** Volunteer 55,891 is the whole-word mirror. All three dated maps assign it to highway 2441. The atlas archived the physical trace in v1.30.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=55891&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L55892) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.30.0/data/sixteen/certificates.csv#L2095)

**Drawing and traversal.** 207 edges per shortest spatial repeat. The v1.30.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-224-sixteen-letter-drawings)

The propagation check holds at move 5,610,590 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLRRLRLRRLRLLRLL.csv) · [Onset window and numbered turns](../../data/sixteen/evidence.zip) · [Verification](../../METHODS.md#the-224-sixteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLRRLRLRRLRLLRLL/highway`, `LLRRLRLRRLRLLRLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRRLRLRRLRLLRLL` in the evidence tables.

`python3 tools/evidence.py LLRRLRLRRLRLLRLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRRLRLRRLRLLRLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRRLRLRRLRLLRLL 1066 -9 -9 5595569
```
<!-- /claim-evidence -->
