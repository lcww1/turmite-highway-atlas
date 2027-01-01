# LLLLLLLLLRRRRRLL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLLLLLLLRRRRRLL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/8d8dc0b2fe1c2b52763e.html#t-2c9ee2ef74660e264721) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLLLLLLLLRRRRRLL and one period](../../images/LLLLLLLLLRRRRRLL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 42,594,520,989 | 42,594,520,990 | 42,594,521,600 | 1,716 | (+4, -4) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the pre-release illustrated index. Historical priority remains open.

[100-billion-move search](../../data/frontier/hundred-billion.csv) · [Ten-billion-move endpoint](../../data/frontier/ten-billion.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLLLLLLLLRRRRRLL)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLLLLLLLLRRRRRLL.lean) proves continuation given the entrance at move 42,594,521,600. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/hundred-billion/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLLLLLLLLRRRRRLL/highway`, `LLLLLLLLLRRRRRLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLLLLLLLRRRRRLL` in the evidence tables.

`python3 tools/evidence.py LLLLLLLLLRRRRRLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLLLLLLLRRRRRLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLLLLLLLRRRRRLL 1716 4 -4 42594521600
```
<!-- /claim-evidence -->
