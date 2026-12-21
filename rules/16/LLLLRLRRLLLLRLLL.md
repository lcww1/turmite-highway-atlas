# LLLLRLRRLLLLRLLL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLLRLRRLLLLRLLL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/22ee4fc7782500ca773c.html#t-ad7176122afceb5b8a6e) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLLLRLRRLLLLRLLL and one period](../../images/LLLLRLRRLLLLRLLL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 1,073,267,829 | 1,073,267,830 | 1,073,267,855 | 512 | (-4, +0) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

[Ten-billion-move search](../../data/frontier/ten-billion.csv) · [One-billion-move endpoint](../../data/frontier/endpoints.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLLLRLRRLLLLRLLL)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLLLRLRRLLLLRLLL.lean) proves continuation given the entrance at move 1,073,267,855. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLLLRLRRLLLLRLLL/highway`, `LLLLRLRRLLLLRLLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLLRLRRLLLLRLLL` in the evidence tables.

`python3 tools/evidence.py LLLLRLRRLLLLRLLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLLRLRRLLLLRLLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLLRLRRLLLLRLLL 512 -4 0 1073267855
```
<!-- /claim-evidence -->
