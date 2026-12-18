# LLRRRLLRRLRLRLL

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRRRLLRRLRLRLL) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/85d7df0a8eeaa0329348.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLRRRLLRRLRLRLL](../../images/LLRRRLLRRLRLRLL.png)

| Quantity | Value |
|---|---:|
| First repeating position | 60,574 |
| Position and incoming heading | 60,575 |
| Full read/write event | 60,896 |
| Least period | 550 |
| Displacement (east, north) | (+5, +5) |

**Previously reported.** Volunteer 27,235 is the whole-word mirror. All three dated maps assign it to highway 1457. The atlas archived the physical trace in v1.27.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=27235&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L27236) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.27.0/data/fifteen/certificates.csv#L1047)

**Drawing and traversal.** 117 edges per shortest spatial repeat. The v1.27.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-154-fifteen-letter-drawings)

The propagation check holds at move 70,950 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLRRRLLRRLRLRLL.csv) · [Onset window and numbered turns](../../data/fifteen/evidence.zip) · [Verification](../../METHODS.md#the-154-fifteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLRRRLLRRLRLRLL/highway`, `LLRRRLLRRLRLRLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRRRLLRRLRLRLL` in the evidence tables.

`python3 tools/evidence.py LLRRRLLRRLRLRLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRRRLLRRLRLRLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRRRLLRRLRLRLL 550 5 5 60896
```
<!-- /claim-evidence -->
