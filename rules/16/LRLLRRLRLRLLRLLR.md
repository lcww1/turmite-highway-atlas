# LRLLRRLRLRLLRLLR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLLRRLRLRLLRLLR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/de9aff79195650be6d31.html#t-223488f499799f396562) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LRLLRRLRLRLLRLLR and one period](../../images/LRLLRRLRLRLLRLLR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 903,189,930 | 903,189,931 | 903,189,931 | 240 | (+2, +2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LRLLRRLRLRLLRLLR.lean) proves continuation given the entrance at move 903,189,931. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LRLLRRLRLRLLRLLR/highway`, `LRLLRRLRLRLLRLLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLLRRLRLRLLRLLR` in the evidence tables.

`python3 tools/evidence.py LRLLRRLRLRLLRLLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLLRRLRLRLLRLLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLLRRLRLRLLRLLR 240 2 2 903189931
```
<!-- /claim-evidence -->
