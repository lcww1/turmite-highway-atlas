# LLLLRRLLRLRRRRLL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLLRRLLRLRRRRLL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/91bc7006e78512e53b53.html#t-202dbc383ff2637fdf8f) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLLLRRLLRLRRRRLL and one period](../../images/LLLLRRLLRLRRRRLL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 4,588,811,614 | 4,588,811,615 | 4,588,811,897 | 872 | (-4, -4) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

[Ten-billion-move search](../../data/frontier/ten-billion.csv) · [One-billion-move endpoint](../../data/frontier/endpoints.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLLLRRLLRLRRRRLL)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLLLRRLLRLRRRRLL.lean) proves continuation given the entrance at move 4,588,811,897. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLLLRRLLRLRRRRLL/highway`, `LLLLRRLLRLRRRRLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLLRRLLRLRRRRLL` in the evidence tables.

`python3 tools/evidence.py LLLLRRLLRLRRRRLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLLRRLLRLRRRRLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLLRRLLRLRRRRLL 872 -4 -4 4588811897
```
<!-- /claim-evidence -->
