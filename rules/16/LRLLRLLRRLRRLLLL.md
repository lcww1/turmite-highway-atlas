# LRLLRLLRRLRRLLLL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLLRLLRRLRRLLLL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/1b770f2c5f6e0d4fb0a1.html#t-f4dc0a7230bcf7d611fa) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LRLLRLLRRLRRLLLL and one period](../../images/LRLLRLLRRLRRLLLL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 2,247,703,022 | 2,247,703,023 | 2,247,703,058 | 2,652 | (-18, +18) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

[Ten-billion-move search](../../data/frontier/ten-billion.csv) · [One-billion-move endpoint](../../data/frontier/endpoints.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LRLLRLLRRLRRLLLL)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LRLLRLLRRLRRLLLL.lean) proves continuation given the entrance at move 2,247,703,058. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LRLLRLLRRLRRLLLL/highway`, `LRLLRLLRRLRRLLLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLLRLLRRLRRLLLL` in the evidence tables.

`python3 tools/evidence.py LRLLRLLRRLRRLLLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLLRLLRRLRRLLLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLLRLLRRLRRLLLL 2652 -18 18 2247703058
```
<!-- /claim-evidence -->
