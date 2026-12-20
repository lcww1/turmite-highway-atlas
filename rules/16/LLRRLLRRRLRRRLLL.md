# LLRRLLRRRLRRRLLL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRRLLRRRLRRRLLL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/34480869e8ed59e64b66.html#t-201797b6fba1f8acea16) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLRRLLRRRLRRRLLL and one period](../../images/LLRRLLRRRLRRRLLL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 800,026,909 | 800,026,910 | 800,026,912 | 1,606 | (-7, -7) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLRRLLRRRLRRRLLL.lean) proves continuation given the entrance at move 800,026,912. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLRRLLRRRLRRRLLL/highway`, `LLRRLLRRRLRRRLLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRRLLRRRLRRRLLL` in the evidence tables.

`python3 tools/evidence.py LLRRLLRRRLRRRLLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRRLLRRRLRRRLLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRRLLRRRLRRRLLL 1606 -7 -7 800026912
```
<!-- /claim-evidence -->
