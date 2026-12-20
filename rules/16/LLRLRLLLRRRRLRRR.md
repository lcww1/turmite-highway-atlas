# LLRLRLLLRRRRLRRR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRLRLLLRRRRLRRR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/ef600cbbdde3c9ba6bb2.html#t-cfaf9c067048cd2b41a7) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLRLRLLLRRRRLRRR and one period](../../images/LLRLRLLLRRRRLRRR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 678,233,452 | 678,233,453 | 678,233,868 | 876 | (+6, +6) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLRLRLLLRRRRLRRR.lean) proves continuation given the entrance at move 678,233,868. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLRLRLLLRRRRLRRR/highway`, `LLRLRLLLRRRRLRRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRLRLLLRRRRLRRR` in the evidence tables.

`python3 tools/evidence.py LLRLRLLLRRRRLRRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRLRLLLRRRRLRRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRLRLLLRRRRLRRR 876 6 6 678233868
```
<!-- /claim-evidence -->
