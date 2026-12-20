# LLRRLLLLRLRRRLRL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRRLLLLRLRRRLRL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/64f52fbf39627c25958d.html#t-c87eaedafc2f48690089) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLRRLLLLRLRRRLRL and one period](../../images/LLRRLLLLRLRRRLRL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 240,350,054 | 240,350,055 | 240,350,055 | 228 | (+0, -2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLRRLLLLRLRRRLRL.lean) proves continuation given the entrance at move 240,350,055. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLRRLLLLRLRRRLRL/highway`, `LLRRLLLLRLRRRLRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRRLLLLRLRRRLRL` in the evidence tables.

`python3 tools/evidence.py LLRRLLLLRLRRRLRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRRLLLLRLRRRLRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRRLLLLRLRRRLRL 228 0 -2 240350055
```
<!-- /claim-evidence -->
