# LLRLRRLLRRLLLLLR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRLRRLLRRLLLLLR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/de5e91632659e2885013.html#t-f9f849fc5f7964273dc2) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLRLRRLLRRLLLLLR and one period](../../images/LLRLRRLLRRLLLLLR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 327,375,589 | 327,375,590 | 327,375,590 | 704 | (+4, +4) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLRLRRLLRRLLLLLR.lean) proves continuation given the entrance at move 327,375,590. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLRLRRLLRRLLLLLR/highway`, `LLRLRRLLRRLLLLLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRLRRLLRRLLLLLR` in the evidence tables.

`python3 tools/evidence.py LLRLRRLLRRLLLLLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRLRRLLRRLLLLLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRLRRLLRRLLLLLR 704 4 4 327375590
```
<!-- /claim-evidence -->
