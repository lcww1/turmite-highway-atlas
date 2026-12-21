# LLLLRLLRRLLLRLRL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLLRLLRRLLLRLRL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/e962f447c9988000db61.html#t-bcd6a0bcab7a895ec74a) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLLLRLLRRLLLRLRL and one period](../../images/LLLLRLLRRLLLRLRL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 2,211,560,027 | 2,211,560,028 | 2,211,560,028 | 732 | (+4, -4) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

[Ten-billion-move search](../../data/frontier/ten-billion.csv) · [One-billion-move endpoint](../../data/frontier/endpoints.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLLLRLLRRLLLRLRL)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLLLRLLRRLLLRLRL.lean) proves continuation given the entrance at move 2,211,560,028. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLLLRLLRRLLLRLRL/highway`, `LLLLRLLRRLLLRLRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLLRLLRRLLLRLRL` in the evidence tables.

`python3 tools/evidence.py LLLLRLLRRLLLRLRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLLRLLRRLLLRLRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLLRLLRRLLLRLRL 732 4 -4 2211560028
```
<!-- /claim-evidence -->
