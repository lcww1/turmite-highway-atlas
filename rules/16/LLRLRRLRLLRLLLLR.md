# LLRLRRLRLLRLLLLR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRLRRLRLLRLLLLR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/4e61cc32c6e7bdbdbae7.html#t-a279a65bf699ed48ef33) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLRLRRLRLLRLLLLR and one period](../../images/LLRLRRLRLLRLLLLR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 144,106,661 | 144,106,662 | 144,106,662 | 936 | (+6, -6) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLRLRRLRLLRLLLLR.lean) proves continuation given the entrance at move 144,106,662. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLRLRRLRLLRLLLLR/highway`, `LLRLRRLRLLRLLLLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRLRRLRLLRLLLLR` in the evidence tables.

`python3 tools/evidence.py LLRLRRLRLLRLLLLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRLRRLRLLRLLLLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRLRRLRLLRLLLLR 936 6 -6 144106662
```
<!-- /claim-evidence -->
