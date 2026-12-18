# LRLRRRLRRR

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLRRRLRRR) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/5c1b1b3999dab1a860fd.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LRLRRRLRRR](../../images/LRLRRRLRRR.png)

| Quantity | Value |
|---|---:|
| First repeating position | 643,494,213 |
| Position and incoming heading | 643,494,214 |
| Full read/write event | 643,494,214 |
| Least period | 362 |
| Displacement (east, north) | (+1, +3) |

**Previously reported.** Tim McNamara reported the reflected rule RLRLLLRLLL. The atlas recovered the three clocks in the literal L-first orientation. The atlas archived this physical period in v1.16.0. [Tim McNamara](https://github.com/timClicks/turmite-autoresearch/blob/a9dfa4db41fd804621538207b652c955bd8db982/experiments/active/2026-11-late-highway-1e8-board-check/results/recheck_65536/RLRLLLRLLL.csv#L2) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.16.0/data/ten/certificates.csv#L7)

**Drawing and traversal.** 99 edges per shortest spatial repeat. McNamara’s published cycle for RLRLLLRLLL matches both drawing and order. [Comparison source](https://github.com/timClicks/turmite-autoresearch/blob/a9dfa4db41fd804621538207b652c955bd8db982/experiments/archive/2026-10-highway-preconditions/results/seeds.tsv#L561)

[Physical trace](../../data/traces/LRLRRRLRRR.csv) · [Onset window](../../data/ten/LRLRRRLRRR/window.csv) · [Verification](../../METHODS.md#eight-shorter-drawings) · [Sources](../../SOURCES.md#eight-shorter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LRLRRRLRRR/highway`, `LRLRRRLRRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLRRRLRRR` in the evidence tables.

`python3 tools/evidence.py LRLRRRLRRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLRRRLRRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLRRRLRRR 362 1 3 643494214
```
<!-- /claim-evidence -->
