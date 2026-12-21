# LLLLRLLRRRLLRRLL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLLRLLRRRLLRRLL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/fb1c9ecc07bee8374619.html#t-4d042a7cfc0fdbf88a71) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLLLRLLRRRLLRRLL and one period](../../images/LLLLRLLRRRLLRRLL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 5,700,462,879 | 5,700,462,880 | 5,700,463,844 | 1,328 | (+4, -4) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

[Ten-billion-move search](../../data/frontier/ten-billion.csv) · [One-billion-move endpoint](../../data/frontier/endpoints.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLLLRLLRRRLLRRLL)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLLLRLLRRRLLRRLL.lean) proves continuation given the entrance at move 5,700,463,844. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLLLRLLRRRLLRRLL/highway`, `LLLLRLLRRRLLRRLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLLRLLRRRLLRRLL` in the evidence tables.

`python3 tools/evidence.py LLLLRLLRRRLLRRLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLLRLLRRRLLRRLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLLRLLRRRLLRRLL 1328 4 -4 5700463844
```
<!-- /claim-evidence -->
