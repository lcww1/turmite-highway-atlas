# LLRRRLRRLLRLRRLR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRRRLRRLLRLRRLR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/91bc7006e78512e53b53.html#t-981d355da9eec0f54e69) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLRRRLRRLLRLRRLR and one period](../../images/LLRRRLRRLLRLRRLR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 219,902,111 | 219,902,112 | 219,902,116 | 252 | (-2, -2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLRRRLRRLLRLRRLR.lean) proves continuation given the entrance at move 219,902,116. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLRRRLRRLLRLRRLR/highway`, `LLRRRLRRLLRLRRLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRRRLRRLLRLRRLR` in the evidence tables.

`python3 tools/evidence.py LLRRRLRRLLRLRRLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRRRLRRLLRLRRLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRRRLRRLLRLRRLR 252 -2 -2 219902116
```
<!-- /claim-evidence -->
