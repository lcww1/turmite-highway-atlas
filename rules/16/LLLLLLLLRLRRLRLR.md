# LLLLLLLLRLRRLRLR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLLLLLLRLRRLRLR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/91bc7006e78512e53b53.html#t-1ed8be9539ed809f9d08) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLLLLLLLRLRRLRLR and one period](../../images/LLLLLLLLRLRRLRLR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 101,217,737 | 101,217,738 | 101,217,801 | 460 | (+2, +2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLLLLLLLRLRRLRLR.lean) proves continuation given the entrance at move 101,217,801. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLLLLLLLRLRRLRLR/highway`, `LLLLLLLLRLRRLRLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLLLLLLRLRRLRLR` in the evidence tables.

`python3 tools/evidence.py LLLLLLLLRLRRLRLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLLLLLLRLRRLRLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLLLLLLRLRRLRLR 460 2 2 101217801
```
<!-- /claim-evidence -->
