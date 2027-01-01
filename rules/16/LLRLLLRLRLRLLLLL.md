# LLRLLLRLRLRLLLLL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRLLLRLRLRLLLLL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/cf68fc15117c4ad409e2.html#t-76634e209a9c4c129cb7) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLRLLLRLRLRLLLLL and one period](../../images/LLRLLLRLRLRLLLLL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 26,437,046,759 | 26,437,046,760 | 26,437,046,766 | 1,084 | (-4, +4) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the pre-release illustrated index. Historical priority remains open.

[100-billion-move search](../../data/frontier/hundred-billion.csv) · [Ten-billion-move endpoint](../../data/frontier/ten-billion.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLRLLLRLRLRLLLLL)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLRLLLRLRLRLLLLL.lean) proves continuation given the entrance at move 26,437,046,766. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/hundred-billion/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLRLLLRLRLRLLLLL/highway`, `LLRLLLRLRLRLLLLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRLLLRLRLRLLLLL` in the evidence tables.

`python3 tools/evidence.py LLRLLLRLRLRLLLLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRLLLRLRLRLLLLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRLLLRLRLRLLLLL 1084 -4 4 26437046766
```
<!-- /claim-evidence -->
