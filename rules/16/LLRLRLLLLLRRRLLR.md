# LLRLRLLLLLRRRLLR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRLRLLLLLRRRLLR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/14763305e92477e11def.html#t-9a10974cc4ba9a7103d1) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLRLRLLLLLRRRLLR and one period](../../images/LLRLRLLLLLRRRLLR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 8,253,233,919 | 8,253,233,920 | 8,253,247,123 | 2,428 | (+2, -2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

[Ten-billion-move search](../../data/frontier/ten-billion.csv) · [One-billion-move endpoint](../../data/frontier/endpoints.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLRLRLLLLLRRRLLR)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLRLRLLLLLRRRLLR.lean) proves continuation given the entrance at move 8,253,247,123. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLRLRLLLLLRRRLLR/highway`, `LLRLRLLLLLRRRLLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRLRLLLLLRRRLLR` in the evidence tables.

`python3 tools/evidence.py LLRLRLLLLLRRRLLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRLRLLLLLRRRLLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRLRLLLLLRRRLLR 2428 2 -2 8253247123
```
<!-- /claim-evidence -->
