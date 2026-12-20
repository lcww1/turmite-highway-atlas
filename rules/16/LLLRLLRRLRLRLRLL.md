# LLLRLLRRLRLRLRLL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLRLLRRLRLRLRLL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/f0a4a8e74d93833d15a3.html#t-a70633ae44017afb1c05) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLLRLLRRLRLRLRLL and one period](../../images/LLLRLLRRLRLRLRLL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 604,457,606 | 604,457,607 | 604,457,607 | 320 | (+2, +2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLLRLLRRLRLRLRLL.lean) proves continuation given the entrance at move 604,457,607. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLLRLLRRLRLRLRLL/highway`, `LLLRLLRRLRLRLRLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLRLLRRLRLRLRLL` in the evidence tables.

`python3 tools/evidence.py LLLRLLRRLRLRLRLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLRLLRRLRLRLRLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLRLLRRLRLRLRLL 320 2 2 604457607
```
<!-- /claim-evidence -->
