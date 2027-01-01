# LRLRRRLRLRRLLRRL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLRRRLRLRRLLRRL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/4969ec68a31ee9e06907.html#t-4b1e39dcb2ec1966c8dd) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LRLRRRLRLRRLLRRL and one period](../../images/LRLRRRLRLRRLLRRL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 71,743,466,829 | 71,743,466,830 | 71,743,466,830 | 302 | (+1, +3) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the pre-release illustrated index. Historical priority remains open.

[100-billion-move search](../../data/frontier/hundred-billion.csv) · [Ten-billion-move endpoint](../../data/frontier/ten-billion.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LRLRRRLRLRRLLRRL)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LRLRRRLRLRRLLRRL.lean) proves continuation given the entrance at move 71,743,466,830. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/hundred-billion/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LRLRRRLRLRRLLRRL/highway`, `LRLRRRLRLRRLLRRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLRRRLRLRRLLRRL` in the evidence tables.

`python3 tools/evidence.py LRLRRRLRLRRLLRRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLRRRLRLRRLLRRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLRRRLRLRRLLRRL 302 1 3 71743466830
```
<!-- /claim-evidence -->
