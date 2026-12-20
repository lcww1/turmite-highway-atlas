# LLRLRRLRLRRLRRRR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRLRRLRLRRLRRRR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/4a5df1c9bc33d259eaef.html#t-7c05f30bf8bb93318bc3) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLRLRRLRLRRLRRRR and one period](../../images/LLRLRRLRLRRLRRRR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 291,328,166 | 291,328,167 | 291,328,181 | 192 | (+2, -2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLRLRRLRLRRLRRRR.lean) proves continuation given the entrance at move 291,328,181. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLRLRRLRLRRLRRRR/highway`, `LLRLRRLRLRRLRRRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRLRRLRLRRLRRRR` in the evidence tables.

`python3 tools/evidence.py LLRLRRLRLRRLRRRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRLRRLRLRRLRRRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRLRRLRLRRLRRRR 192 2 -2 291328181
```
<!-- /claim-evidence -->
