# LLLRRRLLL

[Open this rule](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLRRRLLL) · [Compare the three walks](https://lcww1.github.io/turmite-highway-atlas/shapes/64646b02f4ecc12a4a25.html#comparison) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period for LLLRRRLLL](../../images/LLLRRRLLL.png)

| Quantity | Value |
|---|---:|
| First repeating position | 6,772,882 |
| Position and incoming heading | 6,772,883 |
| Full read/write event | 6,772,883 |
| Least period | 488 |
| Displacement (east, north) | (-2, -2) |

**Previously reported.** MrCamoga reported the mirror RRRLLLRRR on 19 April 2019. Tim McNamara independently certified the same period. [MrCamoga · volunteer 455](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=455&fields=1023) · [McNamara · rectangle certificate](https://github.com/timClicks/turmite-autoresearch/blob/a9dfa4db41fd804621538207b652c955bd8db982/experiments/archive/2026-10-highway-decider/results/decide_all.csv#L447)

**Earlier drawing.** The earlier mirrored turn sequence matches at phase 309. This walk takes four more moves than LLLLRLRRL to cover the same 36-edge drawing. [Comparison source](https://github.com/timClicks/turmite-autoresearch/blob/a9dfa4db41fd804621538207b652c955bd8db982/experiments/archive/2026-10-highway-preconditions/results/seeds.tsv#L69)

A blank-start replay certified the translated future rays at 6,774,346 moves and again at full onset. Proper divisors fail on the heading cycle. [Physical trace](../../data/traces/LLLRRRLLL.csv) · [Forward window](../../data/period-484/LLLRRRLLL/window.csv) · [Methods](../../METHODS.md#the-36-edge-drawing)

<!-- claim-evidence -->
## Check the evidence

Find `LLLRRRLLL/highway`, `LLLRRRLLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLRRRLLL` in the evidence tables.

`python3 tools/evidence.py LLLRRRLLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLRRRLLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLRRRLLL 488 -2 -2 6772883
```
<!-- /claim-evidence -->
