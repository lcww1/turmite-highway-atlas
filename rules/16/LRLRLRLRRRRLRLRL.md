# LRLRLRLRRRRLRLRL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLRLRLRRRRLRLRL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/7561d7849411a87903e1.html#t-8163e75358f8901c36fd) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LRLRLRLRRRRLRLRL and one period](../../images/LRLRLRLRRRRLRLRL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 1,576,393,650 | 1,576,393,651 | 1,576,393,651 | 436 | (+4, -4) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

[Ten-billion-move search](../../data/frontier/ten-billion.csv) · [One-billion-move endpoint](../../data/frontier/endpoints.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LRLRLRLRRRRLRLRL)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LRLRLRLRRRRLRLRL.lean) proves continuation given the entrance at move 1,576,393,651. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LRLRLRLRRRRLRLRL/highway`, `LRLRLRLRRRRLRLRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLRLRLRRRRLRLRL` in the evidence tables.

`python3 tools/evidence.py LRLRLRLRRRRLRLRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLRLRLRRRRLRLRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLRLRLRRRRLRLRL 436 4 -4 1576393651
```
<!-- /claim-evidence -->
