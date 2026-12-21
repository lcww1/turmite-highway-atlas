# LLRLRLLLLRLRLRRR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRLRLLLLRLRLRRR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/a19c75a68a24dd065113.html#t-a9dfbdff1b5eccaff2a8) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLRLRLLLLRLRLRRR and one period](../../images/LLRLRLLLLRLRLRRR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 4,469,992,935 | 4,469,992,936 | 4,469,992,936 | 6,668 | (-22, -22) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

[Ten-billion-move search](../../data/frontier/ten-billion.csv) · [One-billion-move endpoint](../../data/frontier/endpoints.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLRLRLLLLRLRLRRR)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLRLRLLLLRLRLRRR.lean) proves continuation given the entrance at move 4,469,992,936. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLRLRLLLLRLRLRRR/highway`, `LLRLRLLLLRLRLRRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRLRLLLLRLRLRRR` in the evidence tables.

`python3 tools/evidence.py LLRLRLLLLRLRLRRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRLRLLLLRLRLRRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRLRLLLLRLRLRRR 6668 -22 -22 4469992936
```
<!-- /claim-evidence -->
