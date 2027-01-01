# LRRRLRRRLRRRRLLL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRRRLRRRLRRRRLLL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/7d6845f6be8a0d073d93.html#t-78369c8b2634a25dca9b) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LRRRLRRRLRRRRLLL and one period](../../images/LRRRLRRRLRRRRLLL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 41,485,106,992 | 41,485,106,993 | 41,485,107,002 | 824 | (-4, +4) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the pre-release illustrated index. Historical priority remains open.

[100-billion-move search](../../data/frontier/hundred-billion.csv) · [Ten-billion-move endpoint](../../data/frontier/ten-billion.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LRRRLRRRLRRRRLLL)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LRRRLRRRLRRRRLLL.lean) proves continuation given the entrance at move 41,485,107,002. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/hundred-billion/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LRRRLRRRLRRRRLLL/highway`, `LRRRLRRRLRRRRLLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRRRLRRRLRRRRLLL` in the evidence tables.

`python3 tools/evidence.py LRRRLRRRLRRRRLLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRRRLRRRLRRRRLLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRRRLRRRLRRRRLLL 824 -4 4 41485107002
```
<!-- /claim-evidence -->
