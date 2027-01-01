# LLRLRLLLRLLLLLLR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRLRLLLRLLLLLLR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/974032be715f88148023.html#t-55b50f7628c3173a1743) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLRLRLLLRLLLLLLR and one period](../../images/LLRLRLLLRLLLLLLR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 27,443,240,891 | 27,443,240,892 | 27,443,240,916 | 704 | (-4, +4) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the pre-release illustrated index. Historical priority remains open.

[100-billion-move search](../../data/frontier/hundred-billion.csv) · [Ten-billion-move endpoint](../../data/frontier/ten-billion.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLRLRLLLRLLLLLLR)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLRLRLLLRLLLLLLR.lean) proves continuation given the entrance at move 27,443,240,916. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/hundred-billion/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLRLRLLLRLLLLLLR/highway`, `LLRLRLLLRLLLLLLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRLRLLLRLLLLLLR` in the evidence tables.

`python3 tools/evidence.py LLRLRLLLRLLLLLLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRLRLLLRLLLLLLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRLRLLLRLLLLLLR 704 -4 4 27443240916
```
<!-- /claim-evidence -->
