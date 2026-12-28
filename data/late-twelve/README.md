# Seven twelve-letter highways past 100 million moves

The earlier Atlas walks stopped at 100 million moves. Each of these rules begins translating later. [rayhandestian/slow-ants](https://github.com/rayhandestian/slow-ants/tree/61343926361fb79d435f2beccc10117af84f2507) reported the reflected words in [B.jsonl](https://raw.githubusercontent.com/rayhandestian/slow-ants/61343926361fb79d435f2beccc10117af84f2507/data/B.jsonl). [Records](records.csv) gives the one-based lines and our three clocks. Both walks start north on blank. Swap L and R throughout without rotating the rule. Reflection reverses east and the change from south-positive to north-positive reverses the other component.

| Rule | First translating position | Least period | East, north | B line |
|---|---:|---:|---:|---:|
| [LLLRLLRRRLRR](../../rules/12/LLLRLLRRRLRR.md) | 107,097,549 | 196 | (-2, +2) | 1988 |
| [LRRRLRLRLLLL](../../rules/12/LRRRLRLRLLLL.md) | 109,658,512 | 176 | (-2, +2) | 3343 |
| [LRLLRRLRRRRL](../../rules/12/LRLLRRLRRRRL.md) | 122,602,471 | 800 | (+2, -6) | 2767 |
| [LRLRRLRLRLLL](../../rules/12/LRLRRLRLRLLL.md) | 123,245,413 | 500 | (-4, -4) | 2940 |
| [LLLLRRRRLRLL](../../rules/12/LLLLRRRRLRLL.md) | 141,071,002 | 268 | (+2, -2) | 1942 |
| [LLLRRLRLLRRL](../../rules/12/LLLRRLRLLRRL.md) | 171,849,457 | 482 | (-3, +3) | 2087 |
| [LLRLLLRRRLRL](../../rules/12/LLRLLLRRRLRL.md) | 181,176,226 | 212 | (+2, -2) | 2223 |

Periods 482 and 500 add drawings to the previous 4,832 illustrated rules. Five turn orders join the index. Only the 196 and 212 orders already occurred. These comparisons concern the illustrated index and imply no claim of priority.

## Detection

The [Metal results](metal.csv) retain the last complete move before leaving a 4,096-square board. A suffix test at 50-million-move intervals found zero by 100 million, five by 150 million and seven by 200 million. Six never raised the early drift flag. Check the terminal turn ring even when that flag is zero. A finite board stop is separate from the onset. All seven controls belong to a separate run from the 16-letter searches.

## Verification

[Replay](replays.csv) tests a translated period from the last safe move minus its length and traces the onset backwards. A [second walk](independent.json) checks the clocks, primitive period and translated tape forward from blank. The [entrance checks](entries.csv) include every required ray up to the edge of the finite support, beyond which all cells are blank. Each Lean case proves the prepared propagation theorem and derives continuation from blank **conditional on this numerically checked entrance**. The long blank prefix is computed outside Lean.

From the repository root, with C11, C++17, Python 3 and the pinned Lean toolchain, run the following commands. The last command needs a fresh output directory.

~~~sh
c++ -std=c++17 -O3 tools/replay.cpp -o /tmp/replay
cc -std=c11 -O3 tools/check_window.c -o /tmp/check_window
python3 tools/replay_frontier.py /tmp/replay /tmp/check_window --late-twelve
python3 tools/verify_frontier.py
python3 tools/late_cases.py
cd data/frontier/lean
lake build LateTwelve
lake env python3 kernel.py "$(mktemp -d)/receipts" Propagation LateTwelve $(sed 's/import //' LateTwelve.lean)
~~~

[Kernel receipts](kernel/) bind the checked modules to their source digests. [Axiom report](axioms.txt) lists the dependencies of the fourteen case theorems. The original AllCases import list and its receipts still cover exactly the 838 frontier cases.
