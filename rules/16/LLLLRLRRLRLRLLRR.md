# LLLLRLRRLRLRLLRR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLLRLRRLRLRLLRR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/9ef01b0522a387b27989.html#t-7cc703460a710a558989) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLLLRLRRLRLRLLRR and one period](../../images/LLLLRLRRLRLRLLRR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 370,635,501 | 370,635,502 | 370,635,503 | 568 | (-4, -4) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLLLRLRRLRLRLLRR.lean) proves continuation given the entrance at move 370,635,503. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLLLRLRRLRLRLLRR/highway`, `LLLLRLRRLRLRLLRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLLRLRRLRLRLLRR` in the evidence tables.

`python3 tools/evidence.py LLLLRLRRLRLRLLRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLLRLRRLRLRLLRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLLRLRRLRLRLLRR 568 -4 -4 370635503
```
<!-- /claim-evidence -->
