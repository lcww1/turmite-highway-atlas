# LLRLLLRLRLLLRLRL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRLLLRLRLLLRLRL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/7fc04fc547a1be1d6ad1.html#t-c082042d9038e8a17f0e) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLRLLLRLRLLLRLRL and one period](../../images/LLRLLLRLRLLLRLRL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 59,470,816,625 | 59,470,816,626 | 59,470,816,633 | 1,060 | (-4, -4) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the pre-release illustrated index. Historical priority remains open.

[100-billion-move search](../../data/frontier/hundred-billion.csv) · [Ten-billion-move endpoint](../../data/frontier/ten-billion.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLRLLLRLRLLLRLRL)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLRLLLRLRLLLRLRL.lean) proves continuation given the entrance at move 59,470,816,633. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/hundred-billion/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLRLLLRLRLLLRLRL/highway`, `LLRLLLRLRLLLRLRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRLLLRLRLLLRLRL` in the evidence tables.

`python3 tools/evidence.py LLRLLLRLRLLLRLRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRLLLRLRLLLRLRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRLLLRLRLLLRLRL 1060 -4 -4 59470816633
```
<!-- /claim-evidence -->
