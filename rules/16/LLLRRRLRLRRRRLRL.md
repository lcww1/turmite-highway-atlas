# LLLRRRLRLRRRRLRL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLRRRLRLRRRRLRL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/41a189cde27fa5445874.html#t-f5cc2a80a7f11b7201cf) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLLRRRLRLRRRRLRL and one period](../../images/LLLRRRLRLRRRRLRL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 40,120,307,204 | 40,120,307,205 | 40,120,307,209 | 956 | (-6, +6) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the pre-release illustrated index. Historical priority remains open.

[100-billion-move search](../../data/frontier/hundred-billion.csv) · [Ten-billion-move endpoint](../../data/frontier/ten-billion.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLLRRRLRLRRRRLRL)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLLRRRLRLRRRRLRL.lean) proves continuation given the entrance at move 40,120,307,209. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/hundred-billion/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLLRRRLRLRRRRLRL/highway`, `LLLRRRLRLRRRRLRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLRRRLRLRRRRLRL` in the evidence tables.

`python3 tools/evidence.py LLLRRRLRLRRRRLRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLRRRLRLRRRRLRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLRRRLRLRRRRLRL 956 -6 6 40120307209
```
<!-- /claim-evidence -->
