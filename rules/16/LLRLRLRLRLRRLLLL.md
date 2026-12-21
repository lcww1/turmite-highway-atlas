# LLRLRLRLRLRRLLLL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRLRLRLRLRRLLLL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/d9efec1121b0a7009c16.html#t-b85fc9e652c1591b0141) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLRLRLRLRLRRLLLL and one period](../../images/LLRLRLRLRLRRLLLL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 1,592,417,722 | 1,592,417,723 | 1,592,417,874 | 390 | (+3, -3) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

[Ten-billion-move search](../../data/frontier/ten-billion.csv) · [One-billion-move endpoint](../../data/frontier/endpoints.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLRLRLRLRLRRLLLL)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLRLRLRLRLRRLLLL.lean) proves continuation given the entrance at move 1,592,417,874. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLRLRLRLRLRRLLLL/highway`, `LLRLRLRLRLRRLLLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRLRLRLRLRRLLLL` in the evidence tables.

`python3 tools/evidence.py LLRLRLRLRLRRLLLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRLRLRLRLRRLLLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRLRLRLRLRRLLLL 390 3 -3 1592417874
```
<!-- /claim-evidence -->
