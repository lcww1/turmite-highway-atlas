# LLRRRRLRRRLRRLLR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRRRRLRRRLRRLLR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/91bc7006e78512e53b53.html#t-4572ce12e2639fe13ad0) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLRRRRLRRRLRRLLR and one period](../../images/LLRRRRLRRRLRRLLR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 71,918,731,931 | 71,918,731,932 | 71,918,731,963 | 260 | (+2, +2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the pre-release illustrated index. Historical priority remains open.

[100-billion-move search](../../data/frontier/hundred-billion.csv) · [Ten-billion-move endpoint](../../data/frontier/ten-billion.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLRRRRLRRRLRRLLR)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLRRRRLRRRLRRLLR.lean) proves continuation given the entrance at move 71,918,731,963. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/hundred-billion/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLRRRRLRRRLRRLLR/highway`, `LLRRRRLRRRLRRLLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRRRRLRRRLRRLLR` in the evidence tables.

`python3 tools/evidence.py LLRRRRLRRRLRRLLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRRRRLRRRLRRLLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRRRRLRRRLRRLLR 260 2 2 71918731963
```
<!-- /claim-evidence -->
