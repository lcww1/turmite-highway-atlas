# LRLRRRLRRLRLRRRL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLRRRLRRLRLRRRL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/29fe5519fce691e3b288.html#t-e84a823fd48dc2141537) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LRLRRRLRRLRLRRRL and one period](../../images/LRLRRRLRRLRLRRRL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 133,536,745 | 133,536,746 | 133,536,750 | 576 | (-6, +2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LRLRRRLRRLRLRRRL.lean) proves continuation given the entrance at move 133,536,750. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LRLRRRLRRLRLRRRL/highway`, `LRLRRRLRRLRLRRRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLRRRLRRLRLRRRL` in the evidence tables.

`python3 tools/evidence.py LRLRRRLRRLRLRRRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLRRRLRRLRLRRRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLRRRLRRLRLRRRL 576 -6 2 133536750
```
<!-- /claim-evidence -->
