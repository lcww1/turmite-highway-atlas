# LLRRRLRRRLRLLLRR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRRRLRRRLRLLLRR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/fc6670b345e4078f9e47.html#t-228b4e85ddbe8f95fdbe) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLRRRLRRRLRLLLRR and one period](../../images/LLRRRLRRRLRLLLRR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 48,705,910,193 | 48,705,910,194 | 48,705,910,200 | 1,904 | (+8, +8) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the pre-release illustrated index. Historical priority remains open.

[100-billion-move search](../../data/frontier/hundred-billion.csv) · [Ten-billion-move endpoint](../../data/frontier/ten-billion.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLRRRLRRRLRLLLRR)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLRRRLRRRLRLLLRR.lean) proves continuation given the entrance at move 48,705,910,200. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/hundred-billion/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLRRRLRRRLRLLLRR/highway`, `LLRRRLRRRLRLLLRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRRRLRRRLRLLLRR` in the evidence tables.

`python3 tools/evidence.py LLRRRLRRRLRLLLRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRRRLRRRLRLLLRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRRRLRRRLRLLLRR 1904 8 8 48705910200
```
<!-- /claim-evidence -->
