# LRRRRLRRRLRLRRRL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRRRRLRRRLRLRRRL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/c3032a79d30969fce0c3.html#t-8802601008af7251ed8b) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LRRRRLRRRLRLRRRL and one period](../../images/LRRRRLRRRLRLRRRL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 96,636,446,689 | 96,636,446,690 | 96,636,446,692 | 782 | (-3, +3) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the pre-release illustrated index. Historical priority remains open.

[100-billion-move search](../../data/frontier/hundred-billion.csv) · [Ten-billion-move endpoint](../../data/frontier/ten-billion.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LRRRRLRRRLRLRRRL)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LRRRRLRRRLRLRRRL.lean) proves continuation given the entrance at move 96,636,446,692. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/hundred-billion/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LRRRRLRRRLRLRRRL/highway`, `LRRRRLRRRLRLRRRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRRRRLRRRLRLRRRL` in the evidence tables.

`python3 tools/evidence.py LRRRRLRRRLRLRRRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRRRRLRRRLRLRRRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRRRRLRRRLRLRRRL 782 -3 3 96636446692
```
<!-- /claim-evidence -->
