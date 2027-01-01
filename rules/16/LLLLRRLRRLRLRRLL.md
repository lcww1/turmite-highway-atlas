# LLLLRRLRRLRLRRLL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLLRRLRRLRLRRLL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/3f5a5219d86d703e2752.html#t-8e1df08ca5be9dbb8bf6) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLLLRRLRRLRLRRLL and one period](../../images/LLLLRRLRRLRLRRLL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 61,706,516,586 | 61,706,516,587 | 61,706,516,606 | 114 | (-1, -1) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the pre-release illustrated index. Historical priority remains open.

[100-billion-move search](../../data/frontier/hundred-billion.csv) · [Ten-billion-move endpoint](../../data/frontier/ten-billion.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLLLRRLRRLRLRRLL)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLLLRRLRRLRLRRLL.lean) proves continuation given the entrance at move 61,706,516,606. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/hundred-billion/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLLLRRLRRLRLRRLL/highway`, `LLLLRRLRRLRLRRLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLLRRLRRLRLRRLL` in the evidence tables.

`python3 tools/evidence.py LLLLRRLRRLRLRRLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLLRRLRRLRLRRLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLLRRLRRLRLRRLL 114 -1 -1 61706516606
```
<!-- /claim-evidence -->
