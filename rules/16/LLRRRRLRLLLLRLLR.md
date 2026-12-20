# LLRRRRLRLLLLRLLR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRRRRLRLLLLRLLR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/64f52fbf39627c25958d.html#t-960b836e2c0a45c74f19) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLRRRRLRLLLLRLLR and one period](../../images/LLRRRRLRLLLLRLLR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 243,468,173 | 243,468,174 | 243,468,176 | 172 | (+0, +2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · In earlier index. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLRRRRLRLLLLRLLR.lean) proves continuation given the entrance at move 243,468,176. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLRRRRLRLLLLRLLR/highway`, `LLRRRRLRLLLLRLLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRRRRLRLLLLRLLR` in the evidence tables.

`python3 tools/evidence.py LLRRRRLRLLLLRLLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRRRRLRLLLLRLLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRRRRLRLLLLRLLR 172 0 2 243468176
```
<!-- /claim-evidence -->
