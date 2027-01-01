# LRLLRLLRRLLRRLLL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLLRLLRRLLRRLLL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/d4911cee0a78e137c88d.html#t-ac91c4ce9664346428be) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LRLLRLLRRLLRRLLL and one period](../../images/LRLLRLLRRLLRRLLL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 20,692,842,208 | 20,692,842,209 | 20,692,842,256 | 1,388 | (-10, +10) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the pre-release illustrated index. Historical priority remains open.

[100-billion-move search](../../data/frontier/hundred-billion.csv) · [Ten-billion-move endpoint](../../data/frontier/ten-billion.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LRLLRLLRRLLRRLLL)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LRLLRLLRRLLRRLLL.lean) proves continuation given the entrance at move 20,692,842,256. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/hundred-billion/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LRLLRLLRRLLRRLLL/highway`, `LRLLRLLRRLLRRLLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLLRLLRRLLRRLLL` in the evidence tables.

`python3 tools/evidence.py LRLLRLLRRLLRRLLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLLRLLRRLLRRLLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLLRLLRRLLRRLLL 1388 -10 10 20692842256
```
<!-- /claim-evidence -->
