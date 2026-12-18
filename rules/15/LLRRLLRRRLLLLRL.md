# LLRRLLRRRLLLLRL

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRRLLRRRLLLLRL) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/13e9d99d981742f77519.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLRRLLRRRLLLLRL](../../images/LLRRLLRRRLLLLRL.png)

| Quantity | Value |
|---|---:|
| First repeating position | 103,582 |
| Position and incoming heading | 103,583 |
| Full read/write event | 103,671 |
| Least period | 334 |
| Displacement (east, north) | (-3, -3) |

**Previously reported.** Volunteer 24,115 is the whole-word mirror. All three dated maps assign it to highway 1314. The atlas archived the physical trace in v1.27.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=24115&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L24116) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.27.0/data/fifteen/certificates.csv#L950)

**Drawing and traversal.** 68 edges per shortest spatial repeat. The v1.27.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-154-fifteen-letter-drawings)

The propagation check holds at move 171,342 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLRRLLRRRLLLLRL.csv) · [Onset window and numbered turns](../../data/fifteen/evidence.zip) · [Verification](../../METHODS.md#the-154-fifteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLRRLLRRRLLLLRL/highway`, `LLRRLLRRRLLLLRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRRLLRRRLLLLRL` in the evidence tables.

`python3 tools/evidence.py LLRRLLRRRLLLLRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRRLLRRRLLLLRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRRLLRRRLLLLRL 334 -3 -3 103671
```
<!-- /claim-evidence -->
