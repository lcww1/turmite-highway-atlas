# LRLRLRLRRL

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLRLRLRRL) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/77e625af7b2ebe8dcb56.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LRLRLRLRRL](../../images/LRLRLRLRRL.png)

| Quantity | Value |
|---|---:|
| First repeating position | 287,240,145 |
| Position and incoming heading | 287,240,146 |
| Full read/write event | 287,240,146 |
| Least period | 392 |
| Displacement (east, north) | (+4, +4) |

**Previously reported.** Tim McNamara reported the reflected rule RLRLRLRLLR. The atlas recovered the three clocks in the literal L-first orientation. The atlas archived this physical period in v1.16.0. [Tim McNamara](https://github.com/timClicks/turmite-autoresearch/blob/a9dfa4db41fd804621538207b652c955bd8db982/experiments/active/2026-11-late-highway-1e8-board-check/results/recheck_65536/RLRLRLRLLR.csv#L2) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.16.0/data/ten/certificates.csv#L8)

**Drawing and traversal.** 139 edges per shortest spatial repeat. McNamara’s published cycle for RLRLRLRLLR matches both drawing and order. [Comparison source](https://github.com/timClicks/turmite-autoresearch/blob/a9dfa4db41fd804621538207b652c955bd8db982/experiments/archive/2026-10-highway-preconditions/results/seeds.tsv#L565)

[Physical trace](../../data/traces/LRLRLRLRRL.csv) · [Onset window](../../data/ten/LRLRLRLRRL/window.csv) · [Verification](../../METHODS.md#eight-shorter-drawings) · [Sources](../../SOURCES.md#eight-shorter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LRLRLRLRRL/highway`, `LRLRLRLRRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLRLRLRRL` in the evidence tables.

`python3 tools/evidence.py LRLRLRLRRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLRLRLRRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLRLRLRRL 392 4 4 287240146
```
<!-- /claim-evidence -->
