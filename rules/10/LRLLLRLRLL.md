# LRLLLRLRLL

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLLLRLRLL) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/4c3cbb33a1ffd4015fd4.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LRLLLRLRLL](../../images/LRLLLRLRLL.png)

| Quantity | Value |
|---|---:|
| First repeating position | 13,868,369,365 |
| Position and incoming heading | 13,868,369,366 |
| Full read/write event | 13,868,369,366 |
| Least period | 248 |
| Displacement (east, north) | (-2, -2) |

**Previously reported.** Tim McNamara reported the reflected rule RLRRRLRLRR. The atlas recovered the three clocks in the literal L-first orientation. The atlas archived this physical period in v1.16.0. [Tim McNamara](https://github.com/timClicks/turmite-autoresearch/blob/a9dfa4db41fd804621538207b652c955bd8db982/experiments/archive/2026-10-late-highway-board-check/results/recheck/RLRRRLRLRR.csv#L2) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.16.0/data/ten/certificates.csv#L3)

**Drawing and traversal.** 65 edges per shortest spatial repeat. The v1.16.0 replay records this drawing and order. Historical priority remains open.

[Physical trace](../../data/traces/LRLLLRLRLL.csv) · [Onset window](../../data/ten/LRLLLRLRLL/window.csv) · [Verification](../../METHODS.md#eight-shorter-drawings) · [Sources](../../SOURCES.md#eight-shorter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LRLLLRLRLL/highway`, `LRLLLRLRLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLLLRLRLL` in the evidence tables.

`python3 tools/evidence.py LRLLLRLRLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLLLRLRLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLLLRLRLL 248 -2 -2 13868369366
```
<!-- /claim-evidence -->
