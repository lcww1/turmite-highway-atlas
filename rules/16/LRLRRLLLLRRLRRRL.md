# LRLRRLLLLRRLRRRL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLRRLLLLRRLRRRL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/46fd515ecb6ac86f6179.html#t-604f12ad0a0a3bb62c38) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LRLRRLLLLRRLRRRL and one period](../../images/LRLRRLLLLRRLRRRL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 174,291,049 | 174,291,050 | 174,291,050 | 236 | (-2, -2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LRLRRLLLLRRLRRRL.lean) proves continuation given the entrance at move 174,291,050. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LRLRRLLLLRRLRRRL/highway`, `LRLRRLLLLRRLRRRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLRRLLLLRRLRRRL` in the evidence tables.

`python3 tools/evidence.py LRLRRLLLLRRLRRRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLRRLLLLRRLRRRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLRRLLLLRRLRRRL 236 -2 -2 174291050
```
<!-- /claim-evidence -->
