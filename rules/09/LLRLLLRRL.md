# LLRLLLRRL

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRLLLRRL) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/c1bedf9c8742b7c49d57.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLRLLLRRL](../../images/LLRLLLRRL.png)

| Quantity | Value |
|---|---:|
| First repeating position | 1,535,478,707 |
| Position and incoming heading | 1,535,478,708 |
| Full read/write event | 1,535,478,708 |
| Least period | 324 |
| Displacement (east, north) | (+2, +2) |

**Previously reported.** Tim McNamara reported the reflected rule RRLRRRLLR. The atlas recovered the three clocks in the literal L-first orientation. The atlas archived this physical period in v1.13.0. [Tim McNamara](https://github.com/timClicks/turmite-autoresearch/blob/a9dfa4db41fd804621538207b652c955bd8db982/experiments/archive/2026-10-late-highway-board-check/results/recheck/RRLRRRLLR.csv#L2) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.13.0/data/nine/certificates.csv#L7)

**Drawing and traversal.** 66 edges per shortest spatial repeat. The v1.13.0 replay records this drawing and order. Historical priority remains open.

[Physical trace](../../data/traces/LLRLLLRRL.csv) · [Onset window](../../data/nine/LLRLLLRRL/window.csv) · [Verification](../../METHODS.md#eight-shorter-drawings) · [Sources](../../SOURCES.md#eight-shorter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLRLLLRRL/highway`, `LLRLLLRRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRLLLRRL` in the evidence tables.

`python3 tools/evidence.py LLRLLLRRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRLLLRRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRLLLRRL 324 2 2 1535478708
```
<!-- /claim-evidence -->
