# LLRRLRRRLRRRRLRL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRRLRRRLRRRRLRL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/e4064a6a8e2b08aad552.html#t-d46cab761021b8e78dfa) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLRRLRRRLRRRRLRL and one period](../../images/LLRRLRRRLRRRRLRL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 430,471,201 | 430,471,202 | 430,471,301 | 188 | (-2, +0) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLRRLRRRLRRRRLRL.lean) proves continuation given the entrance at move 430,471,301. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLRRLRRRLRRRRLRL/highway`, `LLRRLRRRLRRRRLRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRRLRRRLRRRRLRL` in the evidence tables.

`python3 tools/evidence.py LLRRLRRRLRRRRLRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRRLRRRLRRRRLRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRRLRRRLRRRRLRL 188 -2 0 430471301
```
<!-- /claim-evidence -->
