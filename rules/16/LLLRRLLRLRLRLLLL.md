# LLLRRLLRLRLRLLLL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLRRLLRLRLRLLLL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/91bc7006e78512e53b53.html#t-fff73b630bf955732ee2) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLLRRLLRLRLRLLLL and one period](../../images/LLLRRLLRLRLRLLLL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 1,281,859,462 | 1,281,859,463 | 1,281,859,463 | 114 | (-1, -1) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

[Ten-billion-move search](../../data/frontier/ten-billion.csv) · [One-billion-move endpoint](../../data/frontier/endpoints.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLLRRLLRLRLRLLLL)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLLRRLLRLRLRLLLL.lean) proves continuation given the entrance at move 1,281,859,463. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLLRRLLRLRLRLLLL/highway`, `LLLRRLLRLRLRLLLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLRRLLRLRLRLLLL` in the evidence tables.

`python3 tools/evidence.py LLLRRLLRLRLRLLLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLRRLLRLRLRLLLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLRRLLRLRLRLLLL 114 -1 -1 1281859463
```
<!-- /claim-evidence -->
