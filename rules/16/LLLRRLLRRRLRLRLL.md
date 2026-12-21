# LLLRRLLRRRLRLRLL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLRRLLRRRLRLRLL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/91bc7006e78512e53b53.html#t-2dfb9e249ca7045bc5b8) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLLRRLLRRRLRLRLL and one period](../../images/LLLRRLLRRRLRLRLL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 2,098,481,621 | 2,098,481,622 | 2,098,481,624 | 244 | (+2, -2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

[Ten-billion-move search](../../data/frontier/ten-billion.csv) · [One-billion-move endpoint](../../data/frontier/endpoints.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLLRRLLRRRLRLRLL)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLLRRLLRRRLRLRLL.lean) proves continuation given the entrance at move 2,098,481,624. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLLRRLLRRRLRLRLL/highway`, `LLLRRLLRRRLRLRLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLRRLLRRRLRLRLL` in the evidence tables.

`python3 tools/evidence.py LLLRRLLRRRLRLRLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLRRLLRRRLRLRLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLRRLLRRRLRLRLL 244 2 -2 2098481624
```
<!-- /claim-evidence -->
