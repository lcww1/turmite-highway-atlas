# LLLLRRRLLRRRLRRL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLLRRRLLRRRLRRL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/3557ae12443e1f9524a7.html#t-5db678623031f9361459) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLLLRRRLLRRRLRRL and one period](../../images/LLLLRRRLLRRRLRRL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 141,475,897 | 141,475,898 | 141,475,921 | 700 | (-4, -4) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLLLRRRLLRRRLRRL.lean) proves continuation given the entrance at move 141,475,921. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLLLRRRLLRRRLRRL/highway`, `LLLLRRRLLRRRLRRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLLRRRLLRRRLRRL` in the evidence tables.

`python3 tools/evidence.py LLLLRRRLLRRRLRRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLLRRRLLRRRLRRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLLRRRLLRRRLRRL 700 -4 -4 141475921
```
<!-- /claim-evidence -->
