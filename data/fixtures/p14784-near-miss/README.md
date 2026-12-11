# A P14,784 near miss with 12 matching turns

The rule `LRRRLLLRLR` produces a near miss at physical step **553,147,334,137** on its blank-start trajectory. At the entry cell it reads **6** where a measured period-14,784 recurrence reads **8**. Both symbols turn left. The two walks then trace the same first 12 moves, with turn word **`LRRRRRLRLLRL`**.

| Near-miss clock | Offset | Reference | Near miss |
|---:|---:|---|---|
| 553,147,334,137 | 0 | At (0, 0) facing east, read 8 and turn left | Same pose, read 6 and turn left |
| 553,147,334,149 | 12 | At (0, 4) facing west, read 3 and turn right | Same pose, read 4 and turn left |
| 553,147,334,150 | 13 | Land at (0, 5) facing north | Land at (0, 3) facing south |

Coordinates in the table are east/north. Each run has its own entry translated to (0, 0). Both ants actually entered facing east. A clock counts completed moves, so the row at offset 12 describes the **departure** that takes the ants to different positions on move 13.

## Reproduce

From this directory, run the following command. Python 3 and its standard library suffice.

```sh
python3 verify.py --trace
```

The JSON gives both initial colours on each of the ten cells read in the first 13 departures. All other cells default to zero. The simulator indexes the literal rule by the current colour, increments that cell modulo ten, turns, then moves one lattice step. Repeat visits use the updated colour. The two small boards preserve every read through departure 12 and the resulting landing at offset 13. The historical trajectories continue on larger boards.

## Cross-check in Tim McNamara’s checker

With the checker checkout available, set `HWY` to its `experiments/active/2026-12-highway-exact-footprint/scripts/hwy.py`, then run both commands. The first compares every read and pose against Tim’s plain walker. The second uses his exact-footprint Method B and the complete archived one-period read word in `period.txt` (one decimal digit per colour, indexed from phase zero and wrapped at 96 digits per line). It constructs the P14,784 plan at phase 9,544 and checks the near-miss board against it. [Version of hwy.py used for this cross-check](https://github.com/timClicks/turmite-autoresearch/blob/1663f6afeeb05416a24d8849588f32a045ec4126/experiments/active/2026-12-highway-exact-footprint/scripts/hwy.py)

```sh
python3 verify.py --tim-hwy "$HWY"
python3 check_method_b.py "$HWY"
```

Method B returns the following witnesses in Tim’s east/south coordinates. Each tuple gives the departure offset, cycle number, phase within this plan, cell, observed colour and expected colour.

```text
first_colour    (0, 0, 0, (0, 0), 6, 8)
first_position  (12, 0, 12, (0, -4), 4, 3)
```

Here `first_position` identifies the departure whose turn first violates the plan. Both heads are still on that cell. Their next positions are two cells apart.

## Where the boards came from

Liam Welsh (lcww1), December 2026. Both entries were recorded on the same blank-start trajectory. The reference entry at **550,901,068,695** was at (−3,920, +10,953), and the near miss at **553,147,334,137** was at (−13,965, −4,566). Each number is a pre-departure clock. In the near miss’s physical frame, the last shared cell is (−13,965, −4,562). The near miss lands at (−13,965, −4,563) while the aligned reference lands at (−13,965, −4,561).

The earlier study recorded three copies of the reference cycle at each of three entries. All three independently supply the same 13 reference departures here. Among 102 screened misses in the 553–554 billion interval, this was the only one with 12 matching turns from its first wrong read. This fixture tests a finite recurrence and its failed entry.

We extracted the initial colours from the saved entry fields and checked the replay against separate physical head traces. In the original evidence pack, the inputs are `data/{historical,misses}-entries.csv`, the corresponding `*-fields.bin.gz` and `*-traces.bin.gz`, `data/footprint.tsv` and `data/cycle.bin`. The source archive `turmite-555b-divergence-evidence.zip` has SHA-256 `20f10d1e1ab6cc671d23ea1f6e74e1e75b57aa6119b758291a15aa7eb9a9056b`.
