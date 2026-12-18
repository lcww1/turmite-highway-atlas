# LLRRRLRLRRLLLRL

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRRRLRLRRLLLRL) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/f961a9da439a7b15df33.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLRRRLRLRRLLLRL](../../images/LLRRRLRLRRLLLRL.png)

| Quantity | Value |
|---|---:|
| First repeating position | 26,475 |
| Position and incoming heading | 26,476 |
| Full read/write event | 26,484 |
| Least period | 1,500 |
| Displacement (east, north) | (-10, +10) |

**Previously reported.** Volunteer 23,715 is the whole-word mirror. All three dated maps assign it to highway 1296. The atlas archived the physical trace in v1.27.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=23715&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L23716) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.27.0/data/fifteen/certificates.csv#L1137)

**Drawing and traversal.** 295 edges per shortest spatial repeat. The v1.27.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-154-fifteen-letter-drawings)

The propagation check holds at move 49,500 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLRRRLRLRRLLLRL.csv) · [Onset window and numbered turns](../../data/fifteen/evidence.zip) · [Verification](../../METHODS.md#the-154-fifteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLRRRLRLRRLLLRL/highway`, `LLRRRLRLRRLLLRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRRRLRLRRLLLRL` in the evidence tables.

`python3 tools/evidence.py LLRRRLRLRRLLLRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRRRLRLRRLLLRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRRRLRLRRLLLRL 1500 -10 10 26484
```
<!-- /claim-evidence -->
