# LLLLRLRRL

[Open this rule](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLLRLRRL) · [Compare the three walks](https://lcww1.github.io/turmite-highway-atlas/shapes/64646b02f4ecc12a4a25.html#comparison) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period for LLLLRLRRL](../../images/LLLLRLRRL.png)

| Quantity | Value |
|---|---:|
| First repeating position | 61,403,828,133 |
| Position and incoming heading | 61,403,828,134 |
| Full read/write event | 61,403,828,358 |
| Least period | 484 |
| Displacement (east, north) | (+2, -2) |

**Previously reported.** Tim McNamara reported the mirrored rule RRRRLRLLR and the same path onset. The numbered search stopped after 100 million moves. [McNamara · larger-board recheck](https://github.com/timClicks/turmite-autoresearch/blob/a9dfa4db41fd804621538207b652c955bd8db982/experiments/archive/2026-10-late-highway-board-check/results/recheck/RRRRLRLLR.csv#L2) · [Volunteer 303 · ID 0](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=303&fields=1023)

**Earlier drawing.** The 36-edge drawing occurs in volunteer rule 455. Volunteer 210,657,071 even has the same period and directed edge counts after alignment, but the two walks diverge after 242 steps. The present turn order was archived in the v1.13.0 replay. [Comparison source](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=210657071&fields=1023)

A blank-start replay certified the translated future rays at 61,403,830,069 moves and again at full onset. Proper divisors fail on the heading cycle. [Physical trace](../../data/traces/LLLLRLRRL.csv) · [Forward window](../../data/nine/LLLLRLRRL/window.csv) · [Methods](../../METHODS.md#the-36-edge-drawing)

<!-- claim-evidence -->
## Check the evidence

Find `LLLLRLRRL/highway`, `LLLLRLRRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLLRLRRL` in the evidence tables.

`python3 tools/evidence.py LLLLRLRRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLLRLRRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLLRLRRL 484 2 -2 61403828358
```
<!-- /claim-evidence -->
