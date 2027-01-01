# LRLRRLRRRLLRLRRR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLRRLRRRLLRLRRR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/42646362d056cd9447ba.html#t-04d6287e12019d63ccdb) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LRLRRLRRRLLRLRRR and one period](../../images/LRLRRLRRRLLRLRRR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 64,238,835,995 | 64,238,835,996 | 64,238,836,839 | 928 | (+6, -2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the pre-release illustrated index. Historical priority remains open.

[100-billion-move search](../../data/frontier/hundred-billion.csv) · [Ten-billion-move endpoint](../../data/frontier/ten-billion.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LRLRRLRRRLLRLRRR)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LRLRRLRRRLLRLRRR.lean) proves continuation given the entrance at move 64,238,836,839. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/hundred-billion/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LRLRRLRRRLLRLRRR/highway`, `LRLRRLRRRLLRLRRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLRRLRRRLLRLRRR` in the evidence tables.

`python3 tools/evidence.py LRLRRLRRRLLRLRRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLRRLRRRLLRLRRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLRRLRRRLLRLRRR 928 6 -2 64238836839
```
<!-- /claim-evidence -->
