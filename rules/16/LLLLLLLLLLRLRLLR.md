# LLLLLLLLLLRLRLLR

![Twelve periods of the period-880 highway and one enlarged period](../../images/LLLLLLLLLLRLRLLR.png)

| From the blank start | Physical moves |
|---|---:|
| First periodic position | 3,780 |
| First periodic position and incoming heading | 3,781 |
| First periodic position, heading and read/write event | 3,782 |
| Least period | 880 |

Every 880 moves the ant travels four cells east and four north. The plate starts at (7, 3), facing north and reading 15.

**Rule determination. Previously reported.** MrCamoga recorded rule 37,888 on 13 July 2019. Three dated maps assign it to highway 1,893. The atlas now gives the exact onsets for this previously certified path. [Langton’s Ant Project · rule 37,888](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=37888&fields=1023)

**Drawing and traversal. Both previously recorded.** One period covers two spatial repeats of a 40-edge drawing. The 196-move traversal and eight distinct 324-move traversals use the same edges in different orders. [Compare ten traversals of the drawing](https://lcww1.github.io/turmite-highway-atlas/shapes/994738c87b383fce94ca.html#comparison)

The head covers two spatial repeats per period. That works out to 440 moves per repeat, compared with 196 for [LLRLRLR](../07/LLRLRLR.md). [Earlier atlas replay](../../data/shape-review/spatial-replays.csv.gz), CSV line 594.

**Proof.** The blank replay checks propagation at move 7,920, reverses to the last failed comparisons and certifies the first full event. [Physical trace](../../data/traces/LLLLLLLLLLRLRLLR.csv) · [Certificate](../../data/period-196/certificate.json) · [Reproduction](../../METHODS.md#the-40-edge-drawing)

[Open the illustrated record](https://lcww1.github.io/turmite-highway-atlas/#LLLLLLLLLLRLRLLR) · [Check coverage for this word](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLLLLLLLLLRLRLLR)

<!-- claim-evidence -->
## Check the evidence

Find `LLLLLLLLLLRLRLLR/highway`, `LLLLLLLLLLRLRLLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLLLLLLLLRLRLLR` in the evidence tables.

`python3 tools/evidence.py LLLLLLLLLLRLRLLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLLLLLLLLRLRLLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLLLLLLLLRLRLLR 880 4 4 3782
```
<!-- /claim-evidence -->
