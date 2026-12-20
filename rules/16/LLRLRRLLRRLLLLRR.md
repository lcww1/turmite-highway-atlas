# LLRLRRLLRRLLLLRR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRLRRLLRRLLLLRR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/82bf566a892a6705a2fe.html#t-c7dfb40fc46baa59a279) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLRLRRLLRRLLLLRR and one period](../../images/LLRLRRLLRRLLLLRR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 599,360,812 | 599,360,813 | 599,361,315 | 1,416 | (-6, -6) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLRLRRLLRRLLLLRR.lean) proves continuation given the entrance at move 599,361,315. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLRLRRLLRRLLLLRR/highway`, `LLRLRRLLRRLLLLRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRLRRLLRRLLLLRR` in the evidence tables.

`python3 tools/evidence.py LLRLRRLLRRLLLLRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRLRRLLRRLLLLRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRLRRLLRRLLLLRR 1416 -6 -6 599361315
```
<!-- /claim-evidence -->
