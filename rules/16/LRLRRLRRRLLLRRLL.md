# LRLRRLRRRLLLRRLL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLRRLRRRLLLRRLL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/cc74668425ea35cbe168.html#t-cb10e1a210caba6ae71c) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LRLRRLRRRLLLRRLL and one period](../../images/LRLRRLRRRLLLRRLL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 510,180,838 | 510,180,839 | 510,181,095 | 680 | (+6, -2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LRLRRLRRRLLLRRLL.lean) proves continuation given the entrance at move 510,181,095. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LRLRRLRRRLLLRRLL/highway`, `LRLRRLRRRLLLRRLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLRRLRRRLLLRRLL` in the evidence tables.

`python3 tools/evidence.py LRLRRLRRRLLLRRLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLRRLRRRLLLRRLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLRRLRRRLLLRRLL 680 6 -2 510181095
```
<!-- /claim-evidence -->
