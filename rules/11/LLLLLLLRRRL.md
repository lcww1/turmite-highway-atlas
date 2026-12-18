# LLLLLLLRRRL

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLLLLLRRRL) · [Compare three walks](https://lcww1.github.io/turmite-highway-atlas/shapes/6ca95678eb8ebcc43639.html#crossings) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLLLLLLRRRL](../../images/LLLLLLLRRRL.png)

| Quantity | Value |
|---|---:|
| First repeating position | 122,599,752 |
| Position and incoming heading | 122,599,753 |
| Full read/write event | 122,600,371 |
| Least period | 620 |
| Displacement (east, north) | (+2, +2) |

**Previously reported.** Langton’s Ant Project volunteer rule 1,151 is the whole-word mirror, assigned highway 145 in all three dated maps. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=1151&fields=1023) · [Atlas · archived physical period](https://github.com/lcww1/turmite-highway-atlas/blob/v1.18.0/data/eleven/LLLLLLLRRRL/trace.csv) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L1152)

**Earlier drawing.** This strip has 32 edges per diagonal repeat. The 268-, 288- and 620-move walks all advance by two repeats. Their edge counts differ. [Earlier 268-move cycle](https://github.com/timClicks/turmite-autoresearch/blob/a9dfa4db41fd804621538207b652c955bd8db982/experiments/archive/2026-10-highway-preconditions/results/seeds.tsv#L60) · [Traversal evidence](../../SOURCES.md#the-32-edge-drawing)

The propagation checker certified the forward rays at move 123,167,340 and again at full onset. No proper divisor preserves the heading sequence. [Physical trace](../../data/traces/LLLLLLLRRRL.csv) · [Onset evidence](../../data/eleven/LLLLLLLRRRL/window.csv) · [Reproduction](../../METHODS.md#the-32-edge-drawing)

<!-- claim-evidence -->
## Check the evidence

Find `LLLLLLLRRRL/highway`, `LLLLLLLRRRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLLLLLRRRL` in the evidence tables.

`python3 tools/evidence.py LLLLLLLRRRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLLLLLRRRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLLLLLRRRL 620 2 2 122600371
```
<!-- /claim-evidence -->
