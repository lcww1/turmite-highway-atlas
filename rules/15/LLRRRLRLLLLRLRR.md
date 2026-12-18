# LLRRRLRLLLLRLRR

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRRRLRLLLLRLRR) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/1b29b105bf8ecc317a4c.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLRRRLRLLLLRLRR](../../images/LLRRRLRLLLLRLRR.png)

| Quantity | Value |
|---|---:|
| First repeating position | 3,742 |
| Position and incoming heading | 3,743 |
| Full read/write event | 3,748 |
| Least period | 494 |
| Displacement (east, north) | (-5, +5) |

**Previously reported.** Volunteer 26,716 is the literal spelling. All three dated maps assign it to highway 1426. The atlas archived the physical trace in v1.27.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=26716&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L26717) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.27.0/data/fifteen/certificates.csv#L1035)

**Drawing and traversal.** 116 edges per shortest spatial repeat. The v1.27.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-154-fifteen-letter-drawings)

The propagation check holds at move 4,446 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLRRRLRLLLLRLRR.csv) · [Onset window and numbered turns](../../data/fifteen/evidence.zip) · [Verification](../../METHODS.md#the-154-fifteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLRRRLRLLLLRLRR/highway`, `LLRRRLRLLLLRLRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRRRLRLLLLRLRR` in the evidence tables.

`python3 tools/evidence.py LLRRRLRLLLLRLRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRRRLRLLLLRLRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRRRLRLLLLRLRR 494 -5 5 3748
```
<!-- /claim-evidence -->
