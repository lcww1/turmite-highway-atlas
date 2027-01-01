# LRRLRLRRLLLLRRRL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRRLRLRRLLLLRRRL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/94463eb67f83cd7bf06d.html#t-d494dc576c33f8dc8087) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LRRLRLRRLLLLRRRL and one period](../../images/LRRLRLRRLLLLRRRL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 71,377,191,068 | 71,377,191,069 | 71,377,191,583 | 672 | (+4, -4) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the pre-release illustrated index. Historical priority remains open.

[100-billion-move search](../../data/frontier/hundred-billion.csv) · [Ten-billion-move endpoint](../../data/frontier/ten-billion.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LRRLRLRRLLLLRRRL)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LRRLRLRRLLLLRRRL.lean) proves continuation given the entrance at move 71,377,191,583. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/hundred-billion/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LRRLRLRRLLLLRRRL/highway`, `LRRLRLRRLLLLRRRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRRLRLRRLLLLRRRL` in the evidence tables.

`python3 tools/evidence.py LRRLRLRRLLLLRRRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRRLRLRRLLLLRRRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRRLRLRRLLLLRRRL 672 4 -4 71377191583
```
<!-- /claim-evidence -->
