# LLLLLRLLLLLLRLLL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLLLRLLLLLLRLLL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/81adfe32ea2c754bf141.html#t-a7b937b306dc13a73655) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLLLLRLLLLLLRLLL and one period](../../images/LLLLLRLLLLLLRLLL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 5,029,518,026 | 5,029,518,027 | 5,029,518,029 | 9,324 | (+16, +16) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

[Ten-billion-move search](../../data/frontier/ten-billion.csv) · [One-billion-move endpoint](../../data/frontier/endpoints.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLLLLRLLLLLLRLLL)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLLLLRLLLLLLRLLL.lean) proves continuation given the entrance at move 5,029,518,029. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLLLLRLLLLLLRLLL/highway`, `LLLLLRLLLLLLRLLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLLLRLLLLLLRLLL` in the evidence tables.

`python3 tools/evidence.py LLLLLRLLLLLLRLLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLLLRLLLLLLRLLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLLLRLLLLLLRLLL 9324 16 16 5029518029
```
<!-- /claim-evidence -->
