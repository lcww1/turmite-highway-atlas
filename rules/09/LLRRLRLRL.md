# LLRRLRLRL

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRRLRLRL) · [Compare three walks](https://lcww1.github.io/turmite-highway-atlas/shapes/6ca95678eb8ebcc43639.html#crossings) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLRRLRLRL](../../images/LLRRLRLRL.png)

| Quantity | Value |
|---|---:|
| First repeating position | 11,916,159 |
| Position and incoming heading | 11,916,160 |
| Full read/write event | 11,916,160 |
| Least period | 268 |
| Displacement (east, north) | (+2, -2) |

**Previously reported.** Langton’s Ant Project volunteer rule 339 is the whole-word mirror, assigned highway 43 in all three dated maps. Tim McNamara’s published turn cycle agrees after reflection and a cyclic shift. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=339&fields=1023) · [McNamara · rectangle certificate](https://github.com/timClicks/turmite-autoresearch/blob/a9dfa4db41fd804621538207b652c955bd8db982/experiments/archive/2026-10-highway-decider/results/decide_all.csv#L393) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L340)

**Earlier drawing.** This strip has 32 edges per diagonal repeat. The 268-, 288- and 620-move walks all advance by two repeats. Their edge counts differ. [Earlier 268-move cycle](https://github.com/timClicks/turmite-autoresearch/blob/a9dfa4db41fd804621538207b652c955bd8db982/experiments/archive/2026-10-highway-preconditions/results/seeds.tsv#L60) · [Traversal evidence](../../SOURCES.md#the-32-edge-drawing)

The propagation checker certified the forward rays at move 11,916,963 and again at full onset. No proper divisor preserves the heading sequence. [Physical trace](../../data/traces/LLRRLRLRL.csv) · [Onset evidence](../../data/period-620/LLRRLRLRL/window.csv) · [Reproduction](../../METHODS.md#the-32-edge-drawing)

<!-- claim-evidence -->
## Check the evidence

Find `LLRRLRLRL/highway`, `LLRRLRLRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRRLRLRL` in the evidence tables.

`python3 tools/evidence.py LLRRLRLRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRRLRLRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRRLRLRL 268 2 -2 11916160
```
<!-- /claim-evidence -->
