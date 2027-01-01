# LLLRLLRRLLRLLRLL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLRLLRRLLRLLRLL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/f355ea4719bd6fa83e0d.html#t-d4cb7218b130c8da464b) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLLRLLRRLLRLLRLL and one period](../../images/LLLRLLRRLLRLLRLL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 24,657,090,559 | 24,657,090,560 | 24,657,090,560 | 564 | (+4, +4) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the pre-release illustrated index. Historical priority remains open.

[100-billion-move search](../../data/frontier/hundred-billion.csv) · [Ten-billion-move endpoint](../../data/frontier/ten-billion.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLLRLLRRLLRLLRLL)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLLRLLRRLLRLLRLL.lean) proves continuation given the entrance at move 24,657,090,560. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/hundred-billion/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLLRLLRRLLRLLRLL/highway`, `LLLRLLRRLLRLLRLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLRLLRRLLRLLRLL` in the evidence tables.

`python3 tools/evidence.py LLLRLLRRLLRLLRLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLRLLRRLLRLLRLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLRLLRRLLRLLRLL 564 4 4 24657090560
```
<!-- /claim-evidence -->
