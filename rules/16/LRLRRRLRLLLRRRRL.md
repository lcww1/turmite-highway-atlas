# LRLRRRLRLLLRRRRL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLRRRLRLLLRRRRL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/1d6712a4bc63f41f2e93.html#t-10ff354dc7d011b79858) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LRLRRRLRLLLRRRRL and one period](../../images/LRLRRRLRLLLRRRRL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 49,687,334,382 | 49,687,334,383 | 49,687,334,388 | 1,638 | (+3, +9) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the pre-release illustrated index. Historical priority remains open.

[100-billion-move search](../../data/frontier/hundred-billion.csv) · [Ten-billion-move endpoint](../../data/frontier/ten-billion.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LRLRRRLRLLLRRRRL)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LRLRRRLRLLLRRRRL.lean) proves continuation given the entrance at move 49,687,334,388. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/hundred-billion/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LRLRRRLRLLLRRRRL/highway`, `LRLRRRLRLLLRRRRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLRRRLRLLLRRRRL` in the evidence tables.

`python3 tools/evidence.py LRLRRRLRLLLRRRRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLRRRLRLLLRRRRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLRRRLRLLLRRRRL 1638 3 9 49687334388
```
<!-- /claim-evidence -->
