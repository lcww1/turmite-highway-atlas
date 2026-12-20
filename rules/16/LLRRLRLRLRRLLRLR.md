# LLRRLRLRLRRLLRLR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRRLRLRLRRLLRLR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/91bc7006e78512e53b53.html#t-c26fb479ea23a8442cbb) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLRRLRLRLRRLLRLR and one period](../../images/LLRRLRLRLRRLLRLR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 997,191,642 | 997,191,643 | 997,191,643 | 94 | (-1, -1) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLRRLRLRLRRLLRLR.lean) proves continuation given the entrance at move 997,191,643. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLRRLRLRLRRLLRLR/highway`, `LLRRLRLRLRRLLRLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRRLRLRLRRLLRLR` in the evidence tables.

`python3 tools/evidence.py LLRRLRLRLRRLLRLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRRLRLRLRRLLRLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRRLRLRLRRLLRLR 94 -1 -1 997191643
```
<!-- /claim-evidence -->
