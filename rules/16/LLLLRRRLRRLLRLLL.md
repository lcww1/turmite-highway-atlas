# LLLLRRRLRRLLRLLL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLLRRRLRRLLRLLL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/d517ae9c590b58dc757a.html#t-145e5791fa91f3bc290d) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLLLRRRLRRLLRLLL and one period](../../images/LLLLRRRLRRLLRLLL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 1,984,280,387 | 1,984,280,388 | 1,984,280,388 | 1,252 | (+6, -6) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

[Ten-billion-move search](../../data/frontier/ten-billion.csv) · [One-billion-move endpoint](../../data/frontier/endpoints.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLLLRRRLRRLLRLLL)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLLLRRRLRRLLRLLL.lean) proves continuation given the entrance at move 1,984,280,388. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLLLRRRLRRLLRLLL/highway`, `LLLLRRRLRRLLRLLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLLRRRLRRLLRLLL` in the evidence tables.

`python3 tools/evidence.py LLLLRRRLRRLLRLLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLLRRRLRRLLRLLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLLRRRLRRLLRLLL 1252 6 -6 1984280388
```
<!-- /claim-evidence -->
