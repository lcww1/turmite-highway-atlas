# LLLLRLLRRLLRLRLR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLLRLLRRLLRLRLR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/3fdcfa8bd364ceb2de01.html#t-c25f6dc980e9ba3eff30) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLLLRLLRRLLRLRLR and one period](../../images/LLLLRLLRRLLRLRLR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 2,398,294,694 | 2,398,294,695 | 2,398,294,696 | 784 | (+4, -4) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

[Ten-billion-move search](../../data/frontier/ten-billion.csv) · [One-billion-move endpoint](../../data/frontier/endpoints.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLLLRLLRRLLRLRLR)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLLLRLLRRLLRLRLR.lean) proves continuation given the entrance at move 2,398,294,696. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLLLRLLRRLLRLRLR/highway`, `LLLLRLLRRLLRLRLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLLRLLRRLLRLRLR` in the evidence tables.

`python3 tools/evidence.py LLLLRLLRRLLRLRLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLLRLLRRLLRLRLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLLRLLRRLLRLRLR 784 4 -4 2398294696
```
<!-- /claim-evidence -->
