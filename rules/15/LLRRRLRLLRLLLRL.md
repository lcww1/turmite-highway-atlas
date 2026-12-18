# LLRRRLRLLRLLLRL

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRRRLRLLRLLLRL) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/8c4b63d92d454a2a46ad.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLRRRLRLLRLLLRL](../../images/LLRRRLRLLRLLLRL.png)

| Quantity | Value |
|---|---:|
| First repeating position | 2,857 |
| Position and incoming heading | 2,858 |
| Full read/write event | 2,858 |
| Least period | 558 |
| Displacement (east, north) | (-7, -7) |

**Previously reported.** Volunteer 23,971 is the whole-word mirror. All three dated maps assign it to highway 1306. The atlas archived the physical trace in v1.27.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=23971&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L23972) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.27.0/data/fifteen/certificates.csv#L1052)

**Drawing and traversal.** 137 edges per shortest spatial repeat. The v1.27.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-154-fifteen-letter-drawings)

The propagation check holds at move 5,022 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLRRRLRLLRLLLRL.csv) · [Onset window and numbered turns](../../data/fifteen/evidence.zip) · [Verification](../../METHODS.md#the-154-fifteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLRRRLRLLRLLLRL/highway`, `LLRRRLRLLRLLLRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRRRLRLLRLLLRL` in the evidence tables.

`python3 tools/evidence.py LLRRRLRLLRLLLRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRRRLRLLRLLLRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRRRLRLLRLLLRL 558 -7 -7 2858
```
<!-- /claim-evidence -->
