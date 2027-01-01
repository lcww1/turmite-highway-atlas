# LRLRRLRLRRLLRRRL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLRRLRLRRLLRRRL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/b5d21964be744516b569.html#t-ab23844e36f35a60854f) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LRLRRLRLRRLLRRRL and one period](../../images/LRLRRLRLRRLLRRRL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 40,990,174,006 | 40,990,174,007 | 40,990,174,007 | 1,804 | (+6, +6) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the pre-release illustrated index. Historical priority remains open.

[100-billion-move search](../../data/frontier/hundred-billion.csv) · [Ten-billion-move endpoint](../../data/frontier/ten-billion.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LRLRRLRLRRLLRRRL)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LRLRRLRLRRLLRRRL.lean) proves continuation given the entrance at move 40,990,174,007. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/hundred-billion/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LRLRRLRLRRLLRRRL/highway`, `LRLRRLRLRRLLRRRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLRRLRLRRLLRRRL` in the evidence tables.

`python3 tools/evidence.py LRLRRLRLRRLLRRRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLRRLRLRRLLRRRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLRRLRLRRLLRRRL 1804 6 6 40990174007
```
<!-- /claim-evidence -->
