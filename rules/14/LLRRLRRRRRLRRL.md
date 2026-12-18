# LLRRLRRRRRLRRL

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRRLRRRRRLRRL) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/a09bb263d5f6c9bdab9c.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLRRLRRRRRLRRL](../../images/LLRRLRRRRRLRRL.png)

| Quantity | Value |
|---|---:|
| First repeating position | 493,790 |
| Position and incoming heading | 493,791 |
| Full read/write event | 493,791 |
| Least period | 116 |
| Displacement (east, north) | (+2, +0) |

**Previously reported.** Volunteer 9,235 is the whole-word mirror. All three dated maps assign it to highway 614. The atlas archived the physical trace in v1.24.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=9235&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L9236) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.24.0/data/fourteen/certificates.csv#L157)

**Drawing and traversal.** 24 edges per shortest spatial repeat. The v1.24.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-111-fourteen-letter-drawings)

The propagation check holds at move 594,036 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLRRLRRRRRLRRL.csv) · [Onset window and numbered turns](../../data/fourteen/evidence.zip) · [Verification](../../METHODS.md#the-111-fourteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLRRLRRRRRLRRL/highway`, `LLRRLRRRRRLRRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRRLRRRRRLRRL` in the evidence tables.

`python3 tools/evidence.py LLRRLRRRRRLRRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRRLRRRRRLRRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRRLRRRRRLRRL 116 2 0 493791
```
<!-- /claim-evidence -->
