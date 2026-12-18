# LLRRLRLRLRRLL

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRRLRLRLRRLL) · [Compare three walks](https://lcww1.github.io/turmite-highway-atlas/shapes/6ca95678eb8ebcc43639.html#crossings) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLRRLRLRLRRLL](../../images/LLRRLRLRLRRLL.png)

| Quantity | Value |
|---|---:|
| First repeating position | 7,005,453 |
| Position and incoming heading | 7,005,454 |
| Full read/write event | 7,005,454 |
| Least period | 288 |
| Displacement (east, north) | (-2, +2) |

**Previously reported.** Langton’s Ant Project volunteer rule 6,483 is the whole-word mirror, assigned highway 465 in all three dated maps. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=6483&fields=1023) · [Atlas · archived physical period](https://github.com/lcww1/turmite-highway-atlas/blob/v1.21.0/data/thirteen/evidence.zip) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L6484)

**Earlier drawing.** This strip has 32 edges per diagonal repeat. The 268-, 288- and 620-move walks all advance by two repeats. Their edge counts differ. [Earlier 268-move cycle](https://github.com/timClicks/turmite-autoresearch/blob/a9dfa4db41fd804621538207b652c955bd8db982/experiments/archive/2026-10-highway-preconditions/results/seeds.tsv#L60) · [Traversal evidence](../../SOURCES.md#the-32-edge-drawing)

The propagation checker certified the forward rays at move 7,078,176 and again at full onset. No proper divisor preserves the heading sequence. [Physical trace](../../data/traces/LLRRLRLRLRRLL.csv) · [Onset evidence](../../data/thirteen/evidence.zip) · [Reproduction](../../METHODS.md#the-32-edge-drawing)

<!-- claim-evidence -->
## Check the evidence

Find `LLRRLRLRLRRLL/highway`, `LLRRLRLRLRRLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRRLRLRLRRLL` in the evidence tables.

`python3 tools/evidence.py LLRRLRLRLRRLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRRLRLRLRRLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRRLRLRLRRLL 288 -2 2 7005454
```
<!-- /claim-evidence -->
