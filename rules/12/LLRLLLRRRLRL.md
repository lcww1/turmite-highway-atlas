# LLRLLLRRRLRL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRLLLRRRLRL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/eaf84c418174dda3c9f9.html#t-72dca867cb3b1da118eb) · [Seven late highways](../../data/late-twelve/README.md)

![Twelve repeats of LLRLLLRRRLRL and one period](../../images/LLRLLLRRRLRL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 181,176,226 | 181,176,227 | 181,176,238 | 212 | (+2, -2) |

The head starts at the origin facing north on a blank lattice. Pose includes incoming heading. The full event includes the colour read before turning.

Previously reported by [rayhandestian/slow-ants · RRLRRRLLLRLR · B line 2223](https://github.com/rayhandestian/slow-ants/blob/61343926361fb79d435f2beccc10117af84f2507/data/B.jsonl#L2223). Reflect every turn to obtain this word without changing phase.

**Drawing** · In earlier index · **Traversal** · In earlier index. The comparison uses the 4,832 illustrated rules immediately before this update.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLRLLLRRRLRL.lean) proves continuation given the entrance at move 181,176,238. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance from blank. Both numerical walks check the clocks and least period.

[Entrance checks](../../data/late-twelve/entries.csv) · [Axioms](../../data/late-twelve/axioms.txt) · [Rebuild](../../data/late-twelve/README.md#verification)

<!-- claim-evidence -->
## Check the evidence

Find `LLRLLLRRRLRL/highway`, `LLRLLLRRRLRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRLLLRRRLRL` in the evidence tables.

`python3 tools/evidence.py LLRLLLRRRLRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRLLLRRRLRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRLLLRRRLRL 212 2 -2 181176238
```
<!-- /claim-evidence -->
