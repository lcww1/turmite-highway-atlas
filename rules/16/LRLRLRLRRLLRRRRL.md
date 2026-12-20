# LRLRLRLRRLLRRRRL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLRLRLRRLLRRRRL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/77e625af7b2ebe8dcb56.html#t-5449977765590e9eb399) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LRLRLRLRRLLRRRRL and one period](../../images/LRLRLRLRRLLRRRRL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 957,384,241 | 957,384,242 | 957,384,243 | 392 | (-4, +4) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · In earlier index. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LRLRLRLRRLLRRRRL.lean) proves continuation given the entrance at move 957,384,243. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LRLRLRLRRLLRRRRL/highway`, `LRLRLRLRRLLRRRRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLRLRLRRLLRRRRL` in the evidence tables.

`python3 tools/evidence.py LRLRLRLRRLLRRRRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLRLRLRRLLRRRRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLRLRLRRLLRRRRL 392 -4 4 957384243
```
<!-- /claim-evidence -->
