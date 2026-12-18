# LLLLLRLRRL

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLLLRLRRL) · [Compare the walks over equal distances](https://lcww1.github.io/turmite-highway-atlas/shapes/64646b02f4ecc12a4a25.html#equal-distance) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLLLLRLRRL](../../images/LLLLLRLRRL.png)

| Quantity | Value |
|---|---:|
| First repeating position | 1,694,722,459 |
| Position and incoming heading | 1,694,722,460 |
| Full read/write event | 1,694,722,460 |
| Least period | 1,772 |
| Displacement (east, north) | (−6, +6) |

**Previously reported.** Tim McNamara reported the mirror RRRRRLRLLR with the same period and path onset. The atlas archived the full cycle in v1.16.0. [Original report](https://github.com/timClicks/turmite-autoresearch/blob/a9dfa4db41fd804621538207b652c955bd8db982/experiments/archive/2026-10-late-highway-board-check/results/recheck/RRRRRLRLLR.csv#L2) · [Physical trace](../../data/traces/LLLLLRLRRL.csv) · [Onset window](../../data/ten/LLLLLRLRRL/window.csv)

**Earlier drawing.** The 36-edge drawing also occurs at periods 484 and 488. Over the same diagonal distance this walk takes 320 more moves than three periods of LLLLRLRRL. Volunteer 363,340,096 has period 1,772 but draws only 24 edges per repeat. [Earlier drawing](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=455&fields=1023) · [Comparison plate](../../data/period-1772/363340096/plate.png) · [Sources](../../SOURCES.md#period-1772)

The propagation checker certified the future rays at 1,694,729,547 and again at full onset. No proper divisor preserves the heading sequence. [Reproduction](../../METHODS.md#period-1772)

<!-- claim-evidence -->
## Check the evidence

Find `LLLLLRLRRL/highway`, `LLLLLRLRRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLLLRLRRL` in the evidence tables.

`python3 tools/evidence.py LLLLLRLRRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLLLRLRRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLLLRLRRL 1772 -6 6 1694722460
```
<!-- /claim-evidence -->
