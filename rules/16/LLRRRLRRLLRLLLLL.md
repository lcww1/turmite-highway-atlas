# LLRRRLRRLLRLLLLL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRRRLRRLLRLLLLL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/142341f45fc2e6cae283.html#t-4795ba8b800e50907fcd) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLRRRLRRLLRLLLLL and one period](../../images/LLRRRLRRLLRLLLLL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 115,415,570 | 115,415,571 | 115,415,578 | 2,548 | (+0, -14) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLRRRLRRLLRLLLLL.lean) proves continuation given the entrance at move 115,415,578. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLRRRLRRLLRLLLLL/highway`, `LLRRRLRRLLRLLLLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRRRLRRLLRLLLLL` in the evidence tables.

`python3 tools/evidence.py LLRRRLRRLLRLLLLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRRRLRRLLRLLLLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRRRLRRLLRLLLLL 2548 0 -14 115415578
```
<!-- /claim-evidence -->
