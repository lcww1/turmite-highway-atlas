# LLRRRRLRRRLRLRLR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRRRRLRRRLRLRLR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/91bc7006e78512e53b53.html#t-beb9d67cb1a848366a06) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLRRRRLRRRLRLRLR and one period](../../images/LLRRRRLRRRLRLRLR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 131,525,042 | 131,525,043 | 131,525,043 | 106 | (+1, -1) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLRRRRLRRRLRLRLR.lean) proves continuation given the entrance at move 131,525,043. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLRRRRLRRRLRLRLR/highway`, `LLRRRRLRRRLRLRLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRRRRLRRRLRLRLR` in the evidence tables.

`python3 tools/evidence.py LLRRRRLRRRLRLRLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRRRRLRRRLRLRLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRRRRLRRRLRLRLR 106 1 -1 131525043
```
<!-- /claim-evidence -->
