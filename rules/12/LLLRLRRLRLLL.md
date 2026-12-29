# LLLRLRRLRLLL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLRLRRLRLLL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/bf5d80b926c0ceab038e.html#t-3c12587ced2cc6f67b1b) · [21 highways beyond one billion moves](../../data/radeon-ten/README.md)

![Twelve repeats of LLLRLRRLRLLL and one period](../../images/LLLRLRRLRLLL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 1,029,106,792 | 1,029,106,793 | 1,029,106,797 | 2,668 | (+10, +10) |

The head starts at the origin facing north on a blank lattice. Pose includes incoming heading. The full event includes the colour read before turning.

The [ten-billion-move search](https://github.com/lcww1/turmite-highway-atlas/blob/main/data/radeon-ten/README.md) found this highway after the previous one-billion observation. Historical priority has not been assessed.

**Drawing** · Added to index · **Traversal** · Added to index. The comparison uses the 4,859 illustrated rules immediately before this update.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLLRLRRLRLLL.lean) proves continuation given the entrance at move 1,029,106,797. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance from blank. Both numerical walks check the clocks and least period.

[Entrance checks](../../data/radeon-ten/entries.csv) · [Axioms](../../data/radeon-ten/axioms.txt) · [Rebuild](../../data/radeon-ten/README.md#verification)

<!-- claim-evidence -->
## Check the evidence

Find `LLLRLRRLRLLL/highway`, `LLLRLRRLRLLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLRLRRLRLLL` in the evidence tables.

`python3 tools/evidence.py LLLRLRRLRLLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLRLRRLRLLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLRLRRLRLLL 2668 10 10 1029106797
```
<!-- /claim-evidence -->
