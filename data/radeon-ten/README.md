# 21 twelve-letter highways beyond one billion moves

[Browse the 21 plates](https://lcww1.github.io/turmite-highway-atlas/index.html?view=radeon-ten#catalogue) · [Records and drawing identifiers](records.csv) · [Radeon stops](endpoints.csv) · [Entrance tests](entries.csv)

On 29 December 2026 the ten-billion-move search found **21 highways** among the 1,406 rules left by the [one-billion search](../radeon-twelve/README.md). The earliest path begins only 310,482 moves beyond the earlier limit. The latest begins at move 8,646,351,983. Together the searches account for 41 highways among the original 1,426 rules.

The 21 paths trace 20 drawings in 21 turn orders. Five drawings and 14 turn orders are absent from the [4,859 earlier plates](https://github.com/lcww1/turmite-highway-atlas/blob/1ef9f15228471559fac69588a0e48212dc6d0e11/data/shape-members.csv). This comparison does not establish historical priority.

| Rule | Path onset | Least period | East, north | Earlier drawing matches | Earlier order matches |
|---|---:|---:|---:|---:|---:|
| [LRLLRLRRLRLL](../../rules/12/LRLLRLRRLRLL.md) | 1,000,310,482 | 232 | (+2, -2) | 7 | 1 |
| [LLLRLRRLRLLL](../../rules/12/LLLRLRRLRLLL.md) | 1,029,106,792 | 2,668 | (+10, +10) | 0 | 0 |
| [LLRLRRLRLLRR](../../rules/12/LLRLRRLRLLRR.md) | 1,161,576,704 | 912 | (-2, -2) | 0 | 0 |
| [LLLLRLLLRLRR](../../rules/12/LLLLRLLLRLRR.md) | 1,197,558,522 | 1,052 | (-4, +4) | 0 | 0 |
| [LLLLLLRLLRRL](../../rules/12/LLLLLLRLLRRL.md) | 1,364,771,047 | 592 | (+2, -2) | 17 | 0 |
| [LLLRLLRLRLRR](../../rules/12/LLLRLLRLRLRR.md) | 1,455,189,506 | 368 | (-2, +2) | 1 | 1 |
| [LLRRLRRLRRRL](../../rules/12/LLRRLRRLRRRL.md) | 1,640,948,801 | 78 | (-1, +1) | 84 | 0 |
| [LLRLRLRRLLLR](../../rules/12/LLRLRLRRLLLR.md) | 1,747,790,283 | 260 | (+2, -2) | 7 | 2 |
| [LRLLRLLLRLLR](../../rules/12/LRLLRLLLRLLR.md) | 1,812,074,954 | 844 | (+8, +0) | 0 | 0 |
| [LRRLRLLRRLLR](../../rules/12/LRRLRLLRRLLR.md) | 2,313,795,323 | 208 | (-2, +2) | 4 | 1 |
| [LLLRLLRLRLLR](../../rules/12/LLLRLLRLRLLR.md) | 3,013,600,541 | 360 | (-2, -2) | 8 | 0 |
| [LRLRRRLRRRLR](../../rules/12/LRLRRRLRRRLR.md) | 3,629,133,948 | 338 | (-1, -3) | 4 | 3 |
| [LLRLRRLLRLLL](../../rules/12/LLRLRRLLRLLL.md) | 3,988,337,222 | 1,692 | (+8, -8) | 0 | 0 |
| [LRLRLRLRRLLR](../../rules/12/LRLRLRLRRLLR.md) | 4,495,185,813 | 392 | (-4, -4) | 5 | 5 |
| [LLRRRLRRLLRL](../../rules/12/LLRRRLRRLLRL.md) | 4,631,180,405 | 284 | (+2, -2) | 34 | 0 |
| [LRRLRLRRLLRL](../../rules/12/LRRLRLRRLLRL.md) | 5,181,549,450 | 236 | (-2, -2) | 3 | 0 |
| [LRLRLRRLLRRR](../../rules/12/LRLRLRRLLRRR.md) | 6,454,685,419 | 188 | (+2, +2) | 12 | 1 |
| [LRLRRLLLLRLL](../../rules/12/LRLRRLLLLRLL.md) | 6,476,068,247 | 98 | (-1, -1) | 84 | 0 |
| [LLLRRLLLRLRR](../../rules/12/LLLRRLLLRLRR.md) | 6,561,882,433 | 740 | (+4, +4) | 3 | 0 |
| [LLRRLRLLLLLL](../../rules/12/LLRRLRLLLLLL.md) | 7,243,206,449 | 332 | (-2, +2) | 55 | 0 |
| [LLLRLLRRLRLR](../../rules/12/LLLRLLRRLRLR.md) | 8,646,351,983 | 320 | (+2, -2) | 3 | 0 |

## Search

All walks started on a blank grid facing north. The Radeon RX 6700 XT reproduced the one-billion records for all 1,406 primitive words. The [seven previously reported rules](../late-twelve/README.md) were separate controls.

The detector checked the most recent turns every 50 million moves and at board exits. It required nonzero translation, at least four copies and at least 1,024 turns. It tested even periods through 65,536. Thirteen of the 21 positives lacked the early drift flag. A repeated suffix alone cannot certify a highway.

| Board side | Rules tested | Reached ten billion | Verified at edge | Required retry |
|---:|---:|---:|---:|---:|
| 4,096 | 1,406 | 1,189 | 19 | 198 |
| 8,192 | 198 | 164 | 2 | 32 |
| 16,384 | 32 | 11 | 0 | 21 |

The last 21 boundary cases finished on tiled CPU grids. Two implementations agreed at every stored sample. The 1,385 finite observations leave later behaviour open. A finite scan can also miss longer periods or paths starting close to the endpoint.

Each listed GPU stop is the last complete move before leaving the board. For example, [LRLRLRLRRLLR](../../rules/12/LRLRLRLRRLLR.md) reached its first boundary at 2,501,513,191. On a wider board its period-392 path began at 4,495,185,813.

## Verification

[Reverse replay](replays.csv) checks the translated tape from one period before the recorded stop and reconstructs the three onset clocks. The [independent forward walk](independent.json) checks those clocks, the period, the trace and the incoming rays. The clocks track position, then position with incoming heading, then the full event including the colour read.

Each Lean case proves propagation from the prepared tape and a theorem for the blank orbit **conditional on the measured entrance**. The prefix from blank is numerical. [Kernel receipts](kernel/) bind the checked declarations to the imported source modules. The [axiom list](axioms.txt) covers the 42 individual case theorems.

Run these commands from the repository root with C11, C++17, Python 3 and the pinned Lean toolchain.

~~~sh
out=$(mktemp -d)
c++ -std=c++17 -O3 tools/replay.cpp -o "$out/replay"
cc -std=c11 -O3 tools/check_window.c -o "$out/check_window"
python3 tools/replay_frontier.py "$out/replay" "$out/check_window" --radeon-ten
python3 tools/verify_frontier.py
python3 tools/late_cases.py --radeon-ten
cd data/frontier/lean
lake build RadeonTen
lake env python3 kernel.py "$out/receipts" Propagation RadeonTen $(sed 's/import //' RadeonTen.lean)
~~~
