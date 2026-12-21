# LLLLRRLLRLLLLLRL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLLRRLLRLLLLLRL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/afe7408f1b7ac2eb1439.html#t-d564cf484c43e575dff0) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLLLRRLLRLLLLLRL and one period](../../images/LLLLRRLLRLLLLLRL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 8,806,408,516 | 8,806,408,517 | 8,806,408,517 | 1,460 | (+4, -4) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

[Ten-billion-move search](../../data/frontier/ten-billion.csv) · [One-billion-move endpoint](../../data/frontier/endpoints.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLLLRRLLRLLLLLRL)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLLLRRLLRLLLLLRL.lean) proves continuation given the entrance at move 8,806,408,517. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLLLRRLLRLLLLLRL/highway`, `LLLLRRLLRLLLLLRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLLRRLLRLLLLLRL` in the evidence tables.

`python3 tools/evidence.py LLLLRRLLRLLLLLRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLLRRLLRLLLLLRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLLRRLLRLLLLLRL 1460 4 -4 8806408517
```
<!-- /claim-evidence -->
