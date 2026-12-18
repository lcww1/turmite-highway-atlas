# LLLLLLRRLLRRLRLL

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLLLLRRLLRRLRLL) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/96758aaedcf652220085.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLLLLLRRLLRRLRLL](../../images/LLLLLLRRLLRRLRLL.png)

| Quantity | Value |
|---|---:|
| First repeating position | 34,527,988 |
| Position and incoming heading | 34,527,989 |
| Full read/write event | 34,528,349 |
| Least period | 27,626 |
| Displacement (east, north) | (+33, +23) |

**Previously reported.** Volunteer 54,079 is the whole-word mirror. All three dated maps assign it to highway 2395. The atlas archived the physical trace in v1.30.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=54079&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L54080) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.30.0/data/sixteen/certificates.csv#L2219)

**Drawing and traversal.** 1,689 edges per shortest spatial repeat. The v1.30.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-224-sixteen-letter-drawings)

The propagation check holds at move 34,795,690 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLLLLLRRLLRRLRLL.csv) · [Onset window and numbered turns](../../data/sixteen/evidence.zip) · [Verification](../../METHODS.md#the-224-sixteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLLLLLRRLLRRLRLL/highway`, `LLLLLLRRLLRRLRLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLLLLRRLLRRLRLL` in the evidence tables.

`python3 tools/evidence.py LLLLLLRRLLRRLRLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLLLLRRLLRRLRLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLLLLRRLLRRLRLL 27626 33 23 34528349
```
<!-- /claim-evidence -->
