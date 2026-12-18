# LRLLRLRLLL

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLLRLRLLL) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/3b075c35f9dc67b7a267.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LRLLRLRLLL](../../images/LRLLRLRLLL.png)

| Quantity | Value |
|---|---:|
| First repeating position | 9,843,070,163 |
| Position and incoming heading | 9,843,070,164 |
| Full read/write event | 9,843,070,164 |
| Least period | 592 |
| Displacement (east, north) | (+4, -4) |

**Previously reported.** Tim McNamara reported the reflected rule RLRRLRLRRR. The atlas recovered the three clocks in the literal L-first orientation. The atlas archived this physical period in v1.16.0. [Tim McNamara](https://github.com/timClicks/turmite-autoresearch/blob/a9dfa4db41fd804621538207b652c955bd8db982/experiments/archive/2026-10-late-highway-board-check/results/recheck/RLRRLRLRRR.csv#L2) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.16.0/data/ten/certificates.csv#L13)

**Drawing and traversal.** 149 edges per shortest spatial repeat. Volunteer 6,061 on decompressed line 930 matches both drawing and order. [Comparison source](https://github.com/lcww1/turmite-highway-atlas/blob/v1.32.0/data/shape-review/spatial-replays.csv.gz)

[Physical trace](../../data/traces/LRLLRLRLLL.csv) · [Onset window](../../data/ten/LRLLRLRLLL/window.csv) · [Verification](../../METHODS.md#eight-shorter-drawings) · [Sources](../../SOURCES.md#eight-shorter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LRLLRLRLLL/highway`, `LRLLRLRLLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLLRLRLLL` in the evidence tables.

`python3 tools/evidence.py LRLLRLRLLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLLRLRLLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLLRLRLLL 592 4 -4 9843070164
```
<!-- /claim-evidence -->
