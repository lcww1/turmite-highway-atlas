# LRLRLRLRRRLLRRRL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLRLRLRRRLLRRRL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/c42e9cc46a3c4eb28db8.html#t-94a28a7c6b78af3d3f5a) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LRLRLRLRRRLLRRRL and one period](../../images/LRLRLRLRRRLLRRRL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 794,768,646 | 794,768,647 | 794,768,647 | 1,732 | (-10, +10) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LRLRLRLRRRLLRRRL.lean) proves continuation given the entrance at move 794,768,647. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LRLRLRLRRRLLRRRL/highway`, `LRLRLRLRRRLLRRRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLRLRLRRRLLRRRL` in the evidence tables.

`python3 tools/evidence.py LRLRLRLRRRLLRRRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLRLRLRRRLLRRRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLRLRLRRRLLRRRL 1732 -10 10 794768647
```
<!-- /claim-evidence -->
