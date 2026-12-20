# LRLRRLRRRLLLRLRL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLRRLRRRLLLRLRL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/059cc295a0178b512e24.html#t-c81a7c0808bb47034499) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LRLRRLRRRLLLRLRL and one period](../../images/LRLRRLRRRLLLRLRL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 412,864,386 | 412,864,387 | 412,864,387 | 346 | (-1, -3) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LRLRRLRRRLLLRLRL.lean) proves continuation given the entrance at move 412,864,387. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LRLRRLRRRLLLRLRL/highway`, `LRLRRLRRRLLLRLRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLRRLRRRLLLRLRL` in the evidence tables.

`python3 tools/evidence.py LRLRRLRRRLLLRLRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLRRLRRRLLLRLRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLRRLRRRLLLRLRL 346 -1 -3 412864387
```
<!-- /claim-evidence -->
