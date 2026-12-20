# LLRRLRLRLRLLRRLL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRRLRLRLRLLRRLL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/a4f247deee76e60d0f99.html#t-f428a4b0a407451f08f4) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLRRLRLRLRLLRRLL and one period](../../images/LLRRLRLRLRLLRRLL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 309,685,197 | 309,685,198 | 309,685,199 | 816 | (+6, -6) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLRRLRLRLRLLRRLL.lean) proves continuation given the entrance at move 309,685,199. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLRRLRLRLRLLRRLL/highway`, `LLRRLRLRLRLLRRLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRRLRLRLRLLRRLL` in the evidence tables.

`python3 tools/evidence.py LLRRLRLRLRLLRRLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRRLRLRLRLLRRLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRRLRLRLRLLRRLL 816 6 -6 309685199
```
<!-- /claim-evidence -->
