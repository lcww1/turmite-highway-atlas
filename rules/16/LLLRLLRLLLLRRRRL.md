# LLLRLLRLLLLRRRRL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLRLLRLLLLRRRRL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/54a7d8592ee3fdb5d157.html#t-8bf596cf80852a99e2bb) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLLRLLRLLLLRRRRL and one period](../../images/LLLRLLRLLLLRRRRL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 542,202,893 | 542,202,894 | 542,202,894 | 460 | (+2, -2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLLRLLRLLLLRRRRL.lean) proves continuation given the entrance at move 542,202,894. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLLRLLRLLLLRRRRL/highway`, `LLLRLLRLLLLRRRRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLRLLRLLLLRRRRL` in the evidence tables.

`python3 tools/evidence.py LLLRLLRLLLLRRRRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLRLLRLLLLRRRRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLRLLRLLLLRRRRL 460 2 -2 542202894
```
<!-- /claim-evidence -->
