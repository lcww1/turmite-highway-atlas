# LLLLLRLRR

![Twelve periods and one enlarged period of LLLLLRLRR](../../images/LLLLLRLRR.png)

| From the blank start | Physical moves |
|---|---:|
| First periodic position | 348,668 |
| First periodic position and incoming heading | 348,669 |
| First periodic position, heading and read/write event | 348,707 |
| Least period | 216 |

Every 216 moves the ant advances **(-2, +2)** in (east, north) coordinates.

**Rule determination. Previously reported.** Langton’s Ant Project dates this rule record to 2019-04-19. The June 2023 map assigns it to highway 46. McNamara reported the same path onset, period and drift for the whole-word mirror. [Langton’s Ant Project · rule 416, highway 46](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=416&fields=895) · [McNamara’s certificate for the mirror](https://github.com/timClicks/turmite-autoresearch/blob/a9dfa4db41fd804621538207b652c955bd8db982/experiments/archive/2026-10-highway-decider/results/decide_all.csv#L297)

**Drawing. Earlier footprint. Ordered traversal. Earlier traversal.** The atlas first illustrates this drawing in v1.3.0. LLLLLRLRR covers its 29 edges per spatial repeat in 216 moves and LLLRLRRRRL in 168. The published turn cycle agrees with this literal start up to reflection and phase. [Published turn cycle](https://github.com/timClicks/turmite-autoresearch/blob/a9dfa4db41fd804621538207b652c955bd8db982/experiments/archive/2026-10-highway-preconditions/results/seeds.tsv#L45) · [Compare both traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/594e72f60b9b268ae85a.html)

**Proof.** From the literal blank start, the replay certifies propagation at move 349,316, reverses to the last failed comparisons and certifies the first full event. [One physical period](../../data/traces/LLLLLRLRR.csv) · [Proof record](../../data/proof-records.json) · [Methods](../../METHODS.md)

[Open this rule in the atlas](https://lcww1.github.io/turmite-highway-atlas/#LLLLLRLRR) · [Browse the shape index](../../catalogue/shapes.md)

<!-- claim-evidence -->
## Check the evidence

Find `LLLLLRLRR/highway`, `LLLLLRLRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLLLRLRR` in the evidence tables.

`python3 tools/evidence.py LLLLLRLRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLLLRLRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLLLRLRR 216 -2 2 348707
```
<!-- /claim-evidence -->
