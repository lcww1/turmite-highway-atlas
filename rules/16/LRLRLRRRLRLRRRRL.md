# LRLRLRRRLRLRRRRL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLRLRRRLRLRRRRL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/8977a2ffda29e3bcbe6c.html#t-20bc794243b7e27aef8f) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LRLRLRRRLRLRRRRL and one period](../../images/LRLRLRRRLRLRRRRL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 468,588,326 | 468,588,327 | 468,588,327 | 1,352 | (+8, +0) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LRLRLRRRLRLRRRRL.lean) proves continuation given the entrance at move 468,588,327. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LRLRLRRRLRLRRRRL/highway`, `LRLRLRRRLRLRRRRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLRLRRRLRLRRRRL` in the evidence tables.

`python3 tools/evidence.py LRLRLRRRLRLRRRRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLRLRRRLRLRRRRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLRLRRRLRLRRRRL 1352 8 0 468588327
```
<!-- /claim-evidence -->
