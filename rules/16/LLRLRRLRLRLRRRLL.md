# LLRLRRLRLRLRRRLL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRLRRLRLRLRRRLL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/fefcd60995448b7a1d2a.html#t-312894c660d28ed52895) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLRLRRLRLRLRRRLL and one period](../../images/LLRLRRLRLRLRRRLL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 33,700,872,926 | 33,700,872,927 | 33,700,872,927 | 272 | (-2, +2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · In earlier index. The comparison uses the pre-release illustrated index. Historical priority remains open.

[100-billion-move search](../../data/frontier/hundred-billion.csv) · [Ten-billion-move endpoint](../../data/frontier/ten-billion.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLRLRRLRLRLRRRLL)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLRLRRLRLRLRRRLL.lean) proves continuation given the entrance at move 33,700,872,927. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/hundred-billion/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLRLRRLRLRLRRRLL/highway`, `LLRLRRLRLRLRRRLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRLRRLRLRLRRRLL` in the evidence tables.

`python3 tools/evidence.py LLRLRRLRLRLRRRLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRLRRLRLRLRRRLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRLRRLRLRLRRRLL 272 -2 2 33700872927
```
<!-- /claim-evidence -->
