# LLLRLRRRRL

![Twelve periods and one enlarged period of LLLRLRRRRL](../../images/LLLRLRRRRL.png)

| From the blank start | Physical moves |
|---|---:|
| First periodic position | 163,365 |
| First periodic position and incoming heading | 163,366 |
| First periodic position, heading and read/write event | 163,366 |
| Least period | 168 |

Every 168 moves the ant advances **(-2, -2)** in (east, north) coordinates.

**Rule determination. Previously reported.** Langton’s Ant Project dates this rule record to 2019-01-03. The June 2023 map assigns it to highway 58. McNamara reported the same path onset, period and drift for the whole-word mirror. [Langton’s Ant Project · rule 535, highway 58](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=535&fields=895) · [McNamara’s certificate for the mirror](https://github.com/timClicks/turmite-autoresearch/blob/a9dfa4db41fd804621538207b652c955bd8db982/experiments/archive/2026-10-highway-decider/results/decide_all.csv#L669)

**Drawing. Earlier footprint. Ordered traversal. Earlier traversal.** The atlas first illustrates this drawing in v1.3.0. LLLLLRLRR covers its 29 edges per spatial repeat in 216 moves and LLLRLRRRRL in 168. The published turn cycle agrees with this literal start up to reflection and phase. [Published turn cycle](https://github.com/timClicks/turmite-autoresearch/blob/a9dfa4db41fd804621538207b652c955bd8db982/experiments/archive/2026-10-highway-preconditions/results/seeds.tsv#L104) · [Compare both traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/594e72f60b9b268ae85a.html)

**Proof.** From the literal blank start, the replay certifies propagation at move 163,869, reverses to the last failed comparisons and certifies the first full event. [One physical period](../../data/traces/LLLRLRRRRL.csv) · [Proof record](../../data/proof-records.json) · [Methods](../../METHODS.md)

[Open this rule in the atlas](https://lcww1.github.io/turmite-highway-atlas/#LLLRLRRRRL) · [Browse the shape index](../../catalogue/shapes.md)

<!-- claim-evidence -->
## Check the evidence

Find `LLLRLRRRRL/highway`, `LLLRLRRRRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLRLRRRRL` in the evidence tables.

`python3 tools/evidence.py LLLRLRRRRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLRLRRRRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLRLRRRRL 168 -2 -2 163366
```
<!-- /claim-evidence -->
