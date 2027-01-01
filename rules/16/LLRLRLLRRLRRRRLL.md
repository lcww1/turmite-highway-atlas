# LLRLRLLRRLRRRRLL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRLRLLRRLRRRRLL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/54895095de5b9e841901.html#t-4f1a77b51ed44406baa1) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLRLRLLRRLRRRRLL and one period](../../images/LLRLRLLRRLRRRRLL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 86,987,502,328 | 86,987,502,329 | 86,987,502,329 | 260 | (-2, -2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the pre-release illustrated index. Historical priority remains open.

[100-billion-move search](../../data/frontier/hundred-billion.csv) · [Ten-billion-move endpoint](../../data/frontier/ten-billion.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLRLRLLRRLRRRRLL)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLRLRLLRRLRRRRLL.lean) proves continuation given the entrance at move 86,987,502,329. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/hundred-billion/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLRLRLLRRLRRRRLL/highway`, `LLRLRLLRRLRRRRLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRLRLLRRLRRRRLL` in the evidence tables.

`python3 tools/evidence.py LLRLRLLRRLRRRRLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRLRLLRRLRRRRLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRLRLLRRLRRRRLL 260 -2 -2 86987502329
```
<!-- /claim-evidence -->
