# LLLRLRRLLRRRLLLL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLRLRRLLRRRLLLL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/6ec1536e6ae44ca30acf.html#t-02d865081f4aad244ee9) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLLRLRRLLRRRLLLL and one period](../../images/LLLRLRRLLRRRLLLL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 725,767,338 | 725,767,339 | 725,767,339 | 896 | (+4, +4) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLLRLRRLLRRRLLLL.lean) proves continuation given the entrance at move 725,767,339. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLLRLRRLLRRRLLLL/highway`, `LLLRLRRLLRRRLLLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLRLRRLLRRRLLLL` in the evidence tables.

`python3 tools/evidence.py LLLRLRRLLRRRLLLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLRLRRLLRRRLLLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLRLRRLLRRRLLLL 896 4 4 725767339
```
<!-- /claim-evidence -->
