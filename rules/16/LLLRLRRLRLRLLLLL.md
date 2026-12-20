# LLLRLRRLRLRLLLLL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLRLRRLRLRLLLLL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/c67bde5dc58c17c3e3fa.html#t-fd60c69f6b9cf917693e) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLLRLRRLRLRLLLLL and one period](../../images/LLLRLRRLRLRLLLLL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 652,187,399 | 652,187,400 | 652,187,700 | 616 | (+4, -4) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLLRLRRLRLRLLLLL.lean) proves continuation given the entrance at move 652,187,700. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLLRLRRLRLRLLLLL/highway`, `LLLRLRRLRLRLLLLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLRLRRLRLRLLLLL` in the evidence tables.

`python3 tools/evidence.py LLLRLRRLRLRLLLLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLRLRRLRLRLLLLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLRLRRLRLRLLLLL 616 4 -4 652187700
```
<!-- /claim-evidence -->
