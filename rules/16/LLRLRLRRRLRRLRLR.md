# LLRLRLRRRLRRLRLR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRLRLRRRLRRLRLR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/ecb5e4f4187fd84baaa4.html#t-1108fbfcf42a39386b3e) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLRLRLRRRLRRLRLR and one period](../../images/LLRLRLRRRLRRLRLR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 43,134,441,910 | 43,134,441,911 | 43,134,442,142 | 832 | (-6, -6) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the pre-release illustrated index. Historical priority remains open.

[100-billion-move search](../../data/frontier/hundred-billion.csv) · [Ten-billion-move endpoint](../../data/frontier/ten-billion.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLRLRLRRRLRRLRLR)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLRLRLRRRLRRLRLR.lean) proves continuation given the entrance at move 43,134,442,142. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/hundred-billion/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLRLRLRRRLRRLRLR/highway`, `LLRLRLRRRLRRLRLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRLRLRRRLRRLRLR` in the evidence tables.

`python3 tools/evidence.py LLRLRLRRRLRRLRLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRLRLRRRLRRLRLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRLRLRRRLRRLRLR 832 -6 -6 43134442142
```
<!-- /claim-evidence -->
