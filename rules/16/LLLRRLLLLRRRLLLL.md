# LLLRRLLLLRRRLLLL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLRRLLLLRRRLLLL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/c67bde5dc58c17c3e3fa.html#t-9be111fc1a83b0875156) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLLRRLLLLRRRLLLL and one period](../../images/LLLRRLLLLRRRLLLL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 928,149,408 | 928,149,409 | 928,149,620 | 420 | (-2, -2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLLRRLLLLRRRLLLL.lean) proves continuation given the entrance at move 928,149,620. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLLRRLLLLRRRLLLL/highway`, `LLLRRLLLLRRRLLLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLRRLLLLRRRLLLL` in the evidence tables.

`python3 tools/evidence.py LLLRRLLLLRRRLLLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLRRLLLLRRRLLLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLRRLLLLRRRLLLL 420 -2 -2 928149620
```
<!-- /claim-evidence -->
