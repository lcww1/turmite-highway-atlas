# LRRRLRRRRLRRRLRL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRRRLRRRRLRRRLRL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/e1680f35bd5e840586f4.html#t-0902d977c35b73747f34) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LRRRLRRRRLRRRLRL and one period](../../images/LRRRLRRRRLRRRLRL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 35,654,359,272 | 35,654,359,273 | 35,654,359,277 | 792 | (+4, +4) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the pre-release illustrated index. Historical priority remains open.

[100-billion-move search](../../data/frontier/hundred-billion.csv) · [Ten-billion-move endpoint](../../data/frontier/ten-billion.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LRRRLRRRRLRRRLRL)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LRRRLRRRRLRRRLRL.lean) proves continuation given the entrance at move 35,654,359,277. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/hundred-billion/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LRRRLRRRRLRRRLRL/highway`, `LRRRLRRRRLRRRLRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRRRLRRRRLRRRLRL` in the evidence tables.

`python3 tools/evidence.py LRRRLRRRRLRRRLRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRRRLRRRRLRRRLRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRRRLRRRRLRRRLRL 792 4 4 35654359277
```
<!-- /claim-evidence -->
