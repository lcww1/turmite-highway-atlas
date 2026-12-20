# LLRRLRLLRRLRLRRR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRRLRLLRRLRLRRR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/a4f247deee76e60d0f99.html#t-94a2dc45a9f392c5f5f2) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLRRLRLLRRLRLRRR and one period](../../images/LLRRLRLLRRLRLRRR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 919,828,463 | 919,828,464 | 919,828,477 | 106 | (+1, +1) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLRRLRLLRRLRLRRR.lean) proves continuation given the entrance at move 919,828,477. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLRRLRLLRRLRLRRR/highway`, `LLRRLRLLRRLRLRRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRRLRLLRRLRLRRR` in the evidence tables.

`python3 tools/evidence.py LLRRLRLLRRLRLRRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRRLRLLRRLRLRRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRRLRLLRRLRLRRR 106 1 1 919828477
```
<!-- /claim-evidence -->
