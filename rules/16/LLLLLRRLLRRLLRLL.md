# LLLLLRRLLRRLLRLL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLLLRRLLRRLLRLL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/91bc7006e78512e53b53.html#t-546b92468e1e0b13eb3f) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLLLLRRLLRRLLRLL and one period](../../images/LLLLLRRLLRRLLRLL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 20,581,644,504 | 20,581,644,505 | 20,581,644,527 | 348 | (-2, -2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the pre-release illustrated index. Historical priority remains open.

[100-billion-move search](../../data/frontier/hundred-billion.csv) · [Ten-billion-move endpoint](../../data/frontier/ten-billion.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLLLLRRLLRRLLRLL)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLLLLRRLLRRLLRLL.lean) proves continuation given the entrance at move 20,581,644,527. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/hundred-billion/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLLLLRRLLRRLLRLL/highway`, `LLLLLRRLLRRLLRLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLLLRRLLRRLLRLL` in the evidence tables.

`python3 tools/evidence.py LLLLLRRLLRRLLRLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLLLRRLLRRLLRLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLLLRRLLRRLLRLL 348 -2 -2 20581644527
```
<!-- /claim-evidence -->
