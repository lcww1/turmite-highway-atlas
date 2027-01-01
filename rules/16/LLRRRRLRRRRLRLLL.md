# LLRRRRLRRRRLRLLL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRRRRLRRRRLRLLL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/6320b83f125f50946457.html#t-0b74524e22e363152b9a) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLRRRRLRRRRLRLLL and one period](../../images/LLRRRRLRRRRLRLLL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 80,274,577,417 | 80,274,577,418 | 80,274,577,801 | 392 | (-2, -2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the pre-release illustrated index. Historical priority remains open.

[100-billion-move search](../../data/frontier/hundred-billion.csv) · [Ten-billion-move endpoint](../../data/frontier/ten-billion.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLRRRRLRRRRLRLLL)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLRRRRLRRRRLRLLL.lean) proves continuation given the entrance at move 80,274,577,801. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/hundred-billion/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLRRRRLRRRRLRLLL/highway`, `LLRRRRLRRRRLRLLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRRRRLRRRRLRLLL` in the evidence tables.

`python3 tools/evidence.py LLRRRRLRRRRLRLLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRRRRLRRRRLRLLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRRRRLRRRRLRLLL 392 -2 -2 80274577801
```
<!-- /claim-evidence -->
