# Twenty twelve-letter highways past 200 million moves

[Browse all 20 plates](https://lcww1.github.io/turmite-highway-atlas/index.html?view=radeon-twelve#catalogue) · [Records and drawing identifiers](records.csv) · [Radeon stops](endpoints.csv) · [Entrance tests](entries.csv)

The 28–29 December 2026 search tested 1,426 primitive twelve-letter rules. Twenty reached a verified highway. The remaining 1,406 reached one billion moves without a verified highway. The [ten-billion follow-up](../radeon-ten/README.md) found 21 more highways.

The comparison set is the [4,839 earlier plates](https://github.com/lcww1/turmite-highway-atlas/blob/1ed79a2d26ee80ed543e1c3901c87b6d8ce52a03/data/shape-members.csv). The 20 highways give 16 drawings and 20 turn orders. Three drawings and 15 orders did not occur in that set. The comparison does not establish historical priority.

| Rule | Path onset | Least period | East, north | Earlier drawing matches | Earlier order matches |
|---|---:|---:|---:|---:|---:|
| [LLLRRRLRRRLL](../../rules/12/LLLRRRLRRRLL.md) | 281,536,171 | 520 | (-2, +2) | 2 | 0 |
| [LLRRRRLRLLLR](../../rules/12/LLRRRRLRLLLR.md) | 329,063,584 | 204 | (+2, +0) | 3 | 0 |
| [LLRRLLRLLLLR](../../rules/12/LLRRLLRLLLLR.md) | 335,491,414 | 66 | (-1, -1) | 118 | 0 |
| [LLRRRLLLRLLR](../../rules/12/LLRRRLLLRLLR.md) | 358,292,389 | 948 | (+6, +6) | 53 | 0 |
| [LLLRRRRRLRLL](../../rules/12/LLLRRRRRLRLL.md) | 394,029,470 | 162 | (+1, +1) | 31 | 0 |
| [LLRRLLLRLLRR](../../rules/12/LLRRLLLRLLRR.md) | 402,435,905 | 236 | (+2, +2) | 118 | 0 |
| [LRLRLRLRRLRL](../../rules/12/LRLRLRLRRLRL.md) | 442,788,983 | 1132 | (-12, -8) | 19 | 7 |
| [LLLRLRRLRLRR](../../rules/12/LLLRLRRLRLRR.md) | 455,285,114 | 122 | (+1, +1) | 53 | 0 |
| [LLRLRLLRRLRR](../../rules/12/LLRLRLLRRLRR.md) | 482,512,727 | 392 | (-2, -2) | 0 | 0 |
| [LLRRLRRLRLRL](../../rules/12/LLRRLRRLRLRL.md) | 504,911,426 | 148 | (-2, +0) | 11 | 1 |
| [LLRLRLRLRRRL](../../rules/12/LLRLRLRLRRRL.md) | 531,008,472 | 240 | (+2, -2) | 4 | 0 |
| [LLRLLLRRRLRR](../../rules/12/LLRLLLRRRLRR.md) | 542,415,320 | 212 | (+2, -2) | 19 | 7 |
| [LLRLRRLRLLLR](../../rules/12/LLRLRRLRLLLR.md) | 570,520,944 | 224 | (-2, -2) | 5 | 4 |
| [LLLRRLRLLRRR](../../rules/12/LLLRRLRLLRRR.md) | 590,547,903 | 122 | (-1, +1) | 31 | 0 |
| [LRLRLRLRRRLL](../../rules/12/LRLRLRLRRRLL.md) | 687,152,562 | 916 | (-6, +6) | 0 | 0 |
| [LLLRLLLLLRLR](../../rules/12/LLLRLLLLLRLR.md) | 734,196,904 | 376 | (+2, -2) | 3 | 0 |
| [LLRLRRLRLRRR](../../rules/12/LLRLRRLRLRRR.md) | 734,630,746 | 272 | (+2, -2) | 5 | 0 |
| [LLLRRRLLRLRR](../../rules/12/LLLRRRLLRLRR.md) | 803,671,150 | 288 | (-2, +2) | 31 | 0 |
| [LRLRLLRRLRRL](../../rules/12/LRLRLLRRLRRL.md) | 823,350,863 | 228 | (-2, -2) | 2 | 2 |
| [LLRRRLRLRRLR](../../rules/12/LLRRRLRLRRLR.md) | 927,585,290 | 390 | (-3, -3) | 0 | 0 |

## Search

From the [28 December ledger](https://github.com/lcww1/turmite-highway-atlas/blob/1ed79a2d26ee80ed543e1c3901c87b6d8ce52a03/data/coverage/rules.csv), take the 1,442 finite twelve-letter words whose primary second phase ended at 100 million and whose frontier depth was empty. Removing 16 exact repetitions leaves 1,426 literal words. The [seven previously reported highways](../late-twelve/README.md) were separate controls. Their GPU histories matched the earlier run.

All walks started north on blank. At 200 million moves all 1,426 positions and headings matched the reflected [slow-ants observations](https://github.com/rayhandestian/slow-ants/blob/61343926361fb79d435f2beccc10117af84f2507/data/B.jsonl). The reflection swaps L and R throughout while preserving phase. Both position components change sign after conversion to north-positive coordinates.

The Radeon RX 6700 XT checked terminal turn sequences every 50 million moves and at board exits. A hit needed a nonzero translation, at least four copies and at least 1,024 turns. The detector tests even periods through 65,536. Longer periods and late onsets can escape detection. Seventeen of the 20 positives had no early drift signal.

All 20 reached a boundary on a 4,096-square board. The listed stop is the last complete move. The other 12 boundary cases were retried on wider boards. Of the 1,406 finite observations, 1,399 reached one billion on the GPU and seven required tiled CPU walks to finish. The reverse replay rejected 112 sampled suffixes across all board sizes, including repeated observations. A finite repeated suffix alone is insufficient.

## Verification

[Reverse replay](replays.csv) checks the translated tape from one period before the recorded stop and reconstructs the three onset clocks. The [independent forward walk](independent.json) checks those clocks, the period, the trace and the incoming rays. The clocks track position, then position with incoming heading, then the full event including the colour read.

Each Lean case proves propagation from the prepared tape and a theorem for the blank orbit **conditional on the measured entrance**. The prefix from blank is numerical. [Kernel receipts](kernel/) bind the checked declarations to the imported source modules. The [axiom list](axioms.txt) covers the 40 individual case theorems.

Run these commands from the repository root with C11, C++17, Python 3 and the pinned Lean toolchain.

~~~sh
out=$(mktemp -d)
c++ -std=c++17 -O3 tools/replay.cpp -o "$out/replay"
cc -std=c11 -O3 tools/check_window.c -o "$out/check_window"
python3 tools/replay_frontier.py "$out/replay" "$out/check_window" --radeon-twelve
python3 tools/verify_frontier.py
python3 tools/late_cases.py --radeon-twelve
cd data/frontier/lean
lake build RadeonTwelve
lake env python3 kernel.py "$out/receipts" Propagation RadeonTwelve $(sed 's/import //' RadeonTwelve.lean)
~~~
