# LLLLRRRLLRRLRLLL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLLRRRLLRRLRLLL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/eb7c68bd55fb67512282.html#t-33f04cb7d5ec95206049) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLLLRRRLLRRLRLLL and one period](../../images/LLLLRRRLLRRLRLLL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 43,603,072,161 | 43,603,072,162 | 43,603,072,162 | 436 | (+2, -2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the pre-release illustrated index. Historical priority remains open.

[100-billion-move search](../../data/frontier/hundred-billion.csv) · [Ten-billion-move endpoint](../../data/frontier/ten-billion.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLLLRRRLLRRLRLLL)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLLLRRRLLRRLRLLL.lean) proves continuation given the entrance at move 43,603,072,162. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/hundred-billion/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLLLRRRLLRRLRLLL/highway`, `LLLLRRRLLRRLRLLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLLRRRLLRRLRLLL` in the evidence tables.

`python3 tools/evidence.py LLLLRRRLLRRLRLLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLLRRRLLRRLRLLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLLRRRLLRRLRLLL 436 2 -2 43603072162
```
<!-- /claim-evidence -->
