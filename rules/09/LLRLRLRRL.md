# LLRLRLRRL

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRLRLRRL) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/acf250d4077a893a2357.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLRLRLRRL](../../images/LLRLRLRRL.png)

| Quantity | Value |
|---|---:|
| First repeating position | 32,293,738,264 |
| Position and incoming heading | 32,293,738,265 |
| Full read/write event | 32,293,738,265 |
| Least period | 260 |
| Displacement (east, north) | (-2, -2) |

**Previously reported.** Tim McNamara reported the reflected rule RRLRLRLLR. The atlas recovered the three clocks in the literal L-first orientation. The atlas archived this physical period in v1.13.0. [Tim McNamara](https://github.com/timClicks/turmite-autoresearch/blob/a9dfa4db41fd804621538207b652c955bd8db982/experiments/archive/2026-10-late-highway-board-check/results/recheck/RRLRLRLLR.csv#L2) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.13.0/data/nine/certificates.csv#L4)

**Drawing and traversal.** 78 edges per shortest spatial repeat. The v1.13.0 replay records this drawing and order. Historical priority remains open. The later sixteen-letter replay of LLRLRLRRLLRRLLLL follows the same drawing with period 264. [Compare the longer walk](../../rules/16/LLRLRLRRLLRRLLLL.md)

[Physical trace](../../data/traces/LLRLRLRRL.csv) · [Onset window](../../data/nine/LLRLRLRRL/window.csv) · [Verification](../../METHODS.md#eight-shorter-drawings) · [Sources](../../SOURCES.md#eight-shorter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLRLRLRRL/highway`, `LLRLRLRRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRLRLRRL` in the evidence tables.

`python3 tools/evidence.py LLRLRLRRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRLRLRRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRLRLRRL 260 -2 -2 32293738265
```
<!-- /claim-evidence -->
