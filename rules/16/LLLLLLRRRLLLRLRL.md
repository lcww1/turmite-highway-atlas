# LLLLLLRRRLLLRLRL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLLLLRRRLLLRLRL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/e508ef3d79ac5617da84.html#t-31a648289345ab15b923) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLLLLLRRRLLLRLRL and one period](../../images/LLLLLLRRRLLLRLRL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 1,880,618,672 | 1,880,618,673 | 1,880,618,716 | 420 | (+2, -2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

[Ten-billion-move search](../../data/frontier/ten-billion.csv) · [One-billion-move endpoint](../../data/frontier/endpoints.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLLLLLRRRLLLRLRL)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLLLLLRRRLLLRLRL.lean) proves continuation given the entrance at move 1,880,618,716. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLLLLLRRRLLLRLRL/highway`, `LLLLLLRRRLLLRLRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLLLLRRRLLLRLRL` in the evidence tables.

`python3 tools/evidence.py LLLLLLRRRLLLRLRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLLLLRRRLLLRLRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLLLLRRRLLLRLRL 420 2 -2 1880618716
```
<!-- /claim-evidence -->
