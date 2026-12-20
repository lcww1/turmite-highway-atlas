# LRLRRRRLRRRLRLLL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLRRRRLRRRLRLLL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/8f938b2a9f0501185697.html#t-cdcfd132e24aed15b987) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LRLRRRRLRRRLRLLL and one period](../../images/LRLRRRRLRRRLRLLL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 189,241,376 | 189,241,377 | 189,241,397 | 776 | (+2, +6) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LRLRRRRLRRRLRLLL.lean) proves continuation given the entrance at move 189,241,397. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LRLRRRRLRRRLRLLL/highway`, `LRLRRRRLRRRLRLLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLRRRRLRRRLRLLL` in the evidence tables.

`python3 tools/evidence.py LRLRRRRLRRRLRLLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLRRRRLRRRLRLLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLRRRRLRRRLRLLL 776 2 6 189241397
```
<!-- /claim-evidence -->
