# LLLLLRLRLRLLLRRR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLLLRLRLRLLLRRR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/91bc7006e78512e53b53.html#t-d0f7b08b4cc282ffed26) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLLLLRLRLRLLLRRR and one period](../../images/LLLLLRLRLRLLLRRR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 11,728,572,204 | 11,728,572,205 | 11,728,572,213 | 130 | (+1, +1) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the pre-release illustrated index. Historical priority remains open.

[100-billion-move search](../../data/frontier/hundred-billion.csv) · [Ten-billion-move endpoint](../../data/frontier/ten-billion.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLLLLRLRLRLLLRRR)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLLLLRLRLRLLLRRR.lean) proves continuation given the entrance at move 11,728,572,213. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/hundred-billion/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLLLLRLRLRLLLRRR/highway`, `LLLLLRLRLRLLLRRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLLLRLRLRLLLRRR` in the evidence tables.

`python3 tools/evidence.py LLLLLRLRLRLLLRRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLLLRLRLRLLLRRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLLLRLRLRLLLRRR 130 1 1 11728572213
```
<!-- /claim-evidence -->
