# LRLRLRRLR

[Open this rule](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLRLRRLR) · [Inspect the 11 unmatched edges](https://lcww1.github.io/turmite-highway-atlas/shapes/703c1e9ae7fac7aa7294.html#half-step) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period for LRLRLRRLR](../../images/LRLRLRRLR.png)

| Quantity | Value |
|---|---:|
| First repeating position | 45,835,335 |
| Position and incoming heading | 45,835,336 |
| Full read/write event | 45,835,336 |
| Least period | 512 |
| Displacement (east, north) | (−2, −6) |

**Previously reported.** MrCamoga reported this highway on 22 April 2019. McNamara’s mirrored rule RLRLRLLRL has the same path onset and period. [Volunteer 362](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=362&fields=1023) · [McNamara’s certificate](https://github.com/timClicks/turmite-autoresearch/blob/a9dfa4db41fd804621538207b652c955bd8db982/experiments/archive/2026-10-highway-decider/results/decide_all.csv#L315)

**Earlier drawing and traversal.** The published mirrored turns agree at phase 73. Of the 153 edges per spatial repeat, 11 lack a counterpart one cell west and three south. The drawing needs the full displacement. [Published turns](https://github.com/timClicks/turmite-autoresearch/blob/a9dfa4db41fd804621538207b652c955bd8db982/experiments/archive/2026-10-highway-preconditions/results/seeds.tsv#L48)

The blank replay certified future rays at 45,836,871 moves and again at full onset. A separate forward walk confirmed all three clocks. [Physical trace](../../data/traces/LRLRLRRLR.csv) · [Window](../../data/period-512/LRLRLRRLR/window.csv) · [Methods](../../METHODS.md#period-512)

<!-- claim-evidence -->
## Check the evidence

Find `LRLRLRRLR/highway`, `LRLRLRRLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLRLRRLR` in the evidence tables.

`python3 tools/evidence.py LRLRLRRLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLRLRRLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLRLRRLR 512 -2 -6 45835336
```
<!-- /claim-evidence -->
