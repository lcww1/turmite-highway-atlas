# LLRRRLRR

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRRRLRR) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/37e7f3c79caeb3787bdb.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLRRRLRR](../../images/LLRRRLRR.png)

| Quantity | Value |
|---|---:|
| First repeating position | 1,526,265,038,883 |
| Position and incoming heading | 1,526,265,038,884 |
| Full read/write event | 1,526,265,038,884 |
| Least period | 1,940 |
| Displacement (east, north) | (+10, +10) |

**Previously reported.** The Turmite Field Atlas records the literal blank start and all three onset clocks. The recorded physical stop was 1,526,269,720,976 moves. The atlas archived this physical period in v1.21.0. [Field Atlas](https://github.com/lcww1/turmite-field-atlas/blob/1506f68a20a89278f59c2d172ec7a8661a548bd4/data/short-sweep/two-trillion/forecast/analysis/late/LLRRRLRR.row) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.21.0/data/sweep/certificates.csv#L4)

**Drawing and traversal.** 116 edges per shortest spatial repeat. The v1.21.0 replay records this drawing and order. Historical priority remains open. The later sixteen-letter replay of LLLLLLLRRLLRRLRL follows the same drawing with period 3,172. [Compare the longer walk](../../rules/16/LLLLLLLRRLLRRLRL.md)

[Physical trace](../../data/traces/LLRRRLRR.csv) · [Field Atlas follow-up](https://lcww1.github.io/turmite-highway-atlas/sweep.html#LLRRRLRR) · [Verification](../../METHODS.md#eight-shorter-drawings) · [Sources](../../SOURCES.md#eight-shorter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLRRRLRR/highway`, `LLRRRLRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRRRLRR` in the evidence tables.

`python3 tools/evidence.py LLRRRLRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRRRLRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRRRLRR 1940 10 10 1526265038884
```
<!-- /claim-evidence -->
