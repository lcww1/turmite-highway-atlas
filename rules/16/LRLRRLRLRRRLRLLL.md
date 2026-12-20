# LRLRRLRLRRRLRLLL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLRRLRLRRRLRLLL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/2e44c53f27c0a08922a8.html#t-ec17af55d8bb2567a434) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LRLRRLRLRRRLRLLL and one period](../../images/LRLRRLRLRRRLRLLL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 887,700,135 | 887,700,136 | 887,700,136 | 1,196 | (+6, +6) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LRLRRLRLRRRLRLLL.lean) proves continuation given the entrance at move 887,700,136. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LRLRRLRLRRRLRLLL/highway`, `LRLRRLRLRRRLRLLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLRRLRLRRRLRLLL` in the evidence tables.

`python3 tools/evidence.py LRLRRLRLRRRLRLLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLRRLRLRRRLRLLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLRRLRLRRRLRLLL 1196 6 6 887700136
```
<!-- /claim-evidence -->
