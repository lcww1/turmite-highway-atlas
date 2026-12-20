# LLRLRLLLLRLRRLLR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRLRLLLLRLRRLLR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/effff2bc50a01f23f383.html#t-605a63f3ec7aaa9adfe3) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLRLRLLLLRLRRLLR and one period](../../images/LLRLRLLLLRLRRLLR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 822,404,363 | 822,404,364 | 822,404,369 | 1,036 | (+6, -6) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLRLRLLLLRLRRLLR.lean) proves continuation given the entrance at move 822,404,369. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLRLRLLLLRLRRLLR/highway`, `LLRLRLLLLRLRRLLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRLRLLLLRLRRLLR` in the evidence tables.

`python3 tools/evidence.py LLRLRLLLLRLRRLLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRLRLLLLRLRRLLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRLRLLLLRLRRLLR 1036 6 -6 822404369
```
<!-- /claim-evidence -->
