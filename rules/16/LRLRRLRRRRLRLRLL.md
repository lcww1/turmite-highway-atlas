# LRLRRLRRRRLRLRLL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLRRLRRRRLRLRLL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/879a27dd78c6f4d201a5.html#t-f8dca344dc16a39bace3) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LRLRRLRRRRLRLRLL and one period](../../images/LRLRRLRRRRLRLRLL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 13,394,729,915 | 13,394,729,916 | 13,394,729,916 | 708 | (+2, +6) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the pre-release illustrated index. Historical priority remains open.

[100-billion-move search](../../data/frontier/hundred-billion.csv) · [Ten-billion-move endpoint](../../data/frontier/ten-billion.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LRLRRLRRRRLRLRLL)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LRLRRLRRRRLRLRLL.lean) proves continuation given the entrance at move 13,394,729,916. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/hundred-billion/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LRLRRLRRRRLRLRLL/highway`, `LRLRRLRRRRLRLRLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLRRLRRRRLRLRLL` in the evidence tables.

`python3 tools/evidence.py LRLRRLRRRRLRLRLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLRRLRRRRLRLRLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLRRLRRRRLRLRLL 708 2 6 13394729916
```
<!-- /claim-evidence -->
