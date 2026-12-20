# LLLRLLRLRRRLRLRL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLRLLRLRRRLRLRL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/496c47ba3769084cfca5.html#t-c9d02e5d73d66688475d) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLLRLLRLRRRLRLRL and one period](../../images/LLLRLLRLRRRLRLRL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 283,720,174 | 283,720,175 | 283,720,178 | 640 | (+4, +4) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLLRLLRLRRRLRLRL.lean) proves continuation given the entrance at move 283,720,178. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLLRLLRLRRRLRLRL/highway`, `LLLRLLRLRRRLRLRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLRLLRLRRRLRLRL` in the evidence tables.

`python3 tools/evidence.py LLLRLLRLRRRLRLRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLRLLRLRRRLRLRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLRLLRLRRRLRLRL 640 4 4 283720178
```
<!-- /claim-evidence -->
