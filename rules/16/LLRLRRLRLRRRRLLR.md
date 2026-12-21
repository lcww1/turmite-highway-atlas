# LLRLRRLRLRRRRLLR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRLRRLRLRRRRLLR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/c78803804e978ecbaad6.html#t-4f6f31c16bba2ad1e322) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLRLRRLRLRRRRLLR and one period](../../images/LLRLRRLRLRRRRLLR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 6,384,515,611 | 6,384,515,612 | 6,384,515,613 | 1,064 | (+8, -8) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

[Ten-billion-move search](../../data/frontier/ten-billion.csv) · [One-billion-move endpoint](../../data/frontier/endpoints.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLRLRRLRLRRRRLLR)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLRLRRLRLRRRRLLR.lean) proves continuation given the entrance at move 6,384,515,613. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLRLRRLRLRRRRLLR/highway`, `LLRLRRLRLRRRRLLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRLRRLRLRRRRLLR` in the evidence tables.

`python3 tools/evidence.py LLRLRRLRLRRRRLLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRLRRLRLRRRRLLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRLRRLRLRRRRLLR 1064 8 -8 6384515613
```
<!-- /claim-evidence -->
