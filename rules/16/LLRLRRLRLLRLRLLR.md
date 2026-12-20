# LLRLRRLRLLRLRLLR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRLRRLRLLRLRLLR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/4fa78238763335b20887.html#t-c86c3fea474581527a11) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLRLRRLRLLRLRLLR and one period](../../images/LLRLRRLRLLRLRLLR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 558,107,905 | 558,107,906 | 558,107,907 | 720 | (+4, +4) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLRLRRLRLLRLRLLR.lean) proves continuation given the entrance at move 558,107,907. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLRLRRLRLLRLRLLR/highway`, `LLRLRRLRLLRLRLLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRLRRLRLLRLRLLR` in the evidence tables.

`python3 tools/evidence.py LLRLRRLRLLRLRLLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRLRRLRLLRLRLLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRLRRLRLLRLRLLR 720 4 4 558107907
```
<!-- /claim-evidence -->
