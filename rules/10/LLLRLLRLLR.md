# LLLRLLRLLR

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLRLLRLLR) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/069140b77b7ae6e939f6.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLLRLLRLLR](../../images/LLLRLLRLLR.png)

| Quantity | Value |
|---|---:|
| First repeating position | 59,167,953,343 |
| Position and incoming heading | 59,167,953,344 |
| Full read/write event | 59,167,953,627 |
| Least period | 288 |
| Displacement (east, north) | (-2, -2) |

**Previously reported.** Tim McNamara reported the reflected rule RRRLRRLRRL. The atlas recovered the three clocks in the literal L-first orientation. The atlas archived this physical period in v1.16.0. [Tim McNamara](https://github.com/timClicks/turmite-autoresearch/blob/a9dfa4db41fd804621538207b652c955bd8db982/experiments/archive/2026-10-late-highway-board-check/results/recheck/RRRLRRLRRL.csv#L2) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.16.0/data/ten/certificates.csv#L6)

**Drawing and traversal.** 66 edges per shortest spatial repeat. Volunteer 74,292,971 on decompressed line 96 matches the drawing with a different order. [Comparison source](https://github.com/lcww1/turmite-highway-atlas/blob/v1.32.0/data/shape-review/volunteer-replays.csv.gz)

[Physical trace](../../data/traces/LLLRLLRLLR.csv) · [Onset window](../../data/ten/LLLRLLRLLR/window.csv) · [Verification](../../METHODS.md#eight-shorter-drawings) · [Sources](../../SOURCES.md#eight-shorter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLLRLLRLLR/highway`, `LLLRLLRLLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLRLLRLLR` in the evidence tables.

`python3 tools/evidence.py LLLRLLRLLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLRLLRLLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLRLLRLLR 288 -2 -2 59167953627
```
<!-- /claim-evidence -->
