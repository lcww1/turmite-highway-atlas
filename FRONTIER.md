# 838 highways from the GPU frontier

[Browse the 384 new plates](https://lcww1.github.io/turmite-highway-atlas/index.html?view=ten-billion#catalogue) · [Compare all three clocks](https://lcww1.github.io/turmite-highway-atlas/frontier.html) · [Explore 124 added drawings](https://lcww1.github.io/turmite-highway-atlas/shapes.html?set=ten-billion#browse)

The ten-billion-move campaign added 384 literal 16-letter rules that had finite evidence only in the [20 December ledger](https://github.com/lcww1/turmite-highway-atlas/tree/f3444a109a3af2b7a6dc8a97b37a84338c15063a). They give 235 drawings and 357 traversal orders. Of these, 124 drawings and 329 orders are additions to that illustrated index.

Together with the 454 earlier frontier highways, the [838 rules](https://lcww1.github.io/turmite-highway-atlas/index.html?view=frontier#catalogue) give 399 drawings and 752 orders. The rule cards compare with the [19 December index](https://github.com/lcww1/turmite-highway-atlas/tree/d697e37457dd1cbde5de6fd24dee7068aa41d6f5), before both releases. That comparison gives [257 added drawings](https://lcww1.github.io/turmite-highway-atlas/shapes.html?set=frontier#browse) and 716 added orders. Historical priority remains open.

| Stage | Rules | Highways | Finite only at the end of that stage |
|---|---:|---:|---:|
| Pilot | 8,192 | 63 | 8,129 |
| One billion, previously untouched | 17,342 | 338 | 17,004 |
| One billion, Radeon follow-up | 3,926 | 53 | 3,873 |
| Ten billion, M5 Pro | 17,997 | 370 | 17,627 |
| Ten billion, Radeon | 2,880 | 14 | 2,866 |

The Radeon follow-up revisited pilot survivors, so the stages overlap. The [pilot](data/frontier/pilot.csv) used separate Metal and Radeon budgets and recorded 735 unresolved window exits. The [billion-move search](data/frontier/endpoints.csv) reached one billion physical moves from blank for all 21,268 words, including wider runs and CPU replays. Its 20,877 finite results formed the next queue.

## Ten billion moves

[The endpoint table](data/frontier/ten-billion.csv) lists each rule once. Batches starting with `m` ran on the M5 Pro and those starting with `r` ran on the Radeon. The GPU stop and the final measured step can differ. The endpoint source records which walk supplied the last position and incoming heading. All clocks count completed moves from the blank origin.

| Final walk | Highway found before the limit | Reached ten billion with finite evidence only |
|---|---:|---:|
| GPU | 379 | 18,340 |
| Wider CPU board | 5 | 1,724 |
| Sparse CPU replay | 0 | 429 |
| Total | 384 | 20,493 |

For all 384 highways the published period, displacement and full-onset trace predict the measured position and heading at the successful stop. For the other 20,493 rules the finite search leaves eventual behaviour open. Reaching a board edge or rejecting a particular period gives no general exclusion.

Subsequent proofs exclude 91 of those 20,493 historical survivors. [Logarithmic growth](coverage-notes.html#paired-crossings) accounts for 17, [four-sided expansion](coverage-notes.html#four-edges) for one and [starting-room recurrence](coverage-notes.html#face-parity) for eight. The [positional transfer of Josh Miller’s homing theorem](coverage-notes.html#homing) adds 47 and the [extension to equality](coverage-notes.html#homing-equality) adds 18. The current ledger leaves 20,402 open.

The latest full onset was [LLLLRLLLRRLRRRRL](rules/16/LLLLRLLLRRLRRRRL.md) at 9,897,470,641 moves. For [LLRLRLLLLLRRRLLR](rules/16/LLRLRLLLLLRRRLLR.md), the position settles at 8,253,233,919 and the incoming heading one move later. The colour read takes a further 13,203 moves, more than five periods of 2,428.

## How a case qualifies

The GPU maintains a private finite board and turn history per word. A boundary stops that attempt before any move would leave the board. Displacement and periodic suffixes guide the search. No periodicity decision rests on a drift flag.

1. The [C++ checker](tools/replay.cpp) walks from the blank origin facing north, checks a whole period and the translated future rays, and walks backwards to locate the final mismatches. The [replay records](data/frontier/replays.csv) give the original successful probe clocks.
2. A [forward-only C walk](tools/check_window.c) and [independent checks](tools/replay_frontier.py) reproduce the trace, check the least heading period and compare the tape along forward translates. The position, pose and full clocks add incoming heading and then the colour read. There are 651,386 recorded departures across the 838 [cases](data/frontier/records.csv). The [independent receipts](data/frontier/independent.json) include the entrance pose, bounds and tape hashes.
3. The blank tape at the full clock agrees with the Lean entrance on every required forward ray. The [entrance table](data/frontier/entries.csv) accounts for 1,611,158 cell comparisons. Both tapes are zero beyond the enclosing rectangle along each ray. For the 391 one-billion follow-up highways, propagating the full trace to one billion moves also gives the measured position and heading.

Run these commands at the repository root with assertions enabled. The first check uses stored evidence. The two compiled walks rerun the numerical evidence. Omit the word to check all 838 in parallel.

```sh
python3 tools/verify_frontier.py
c++ -std=c++17 -O3 tools/replay.cpp -o replay
cc -std=c11 -O3 tools/check_window.c -o check_window
python3 tools/replay_frontier.py ./replay ./check_window LLLLRLLLRRLRRRRL
```

## Lean

Each [case](data/frontier/lean/Cases) proves continuation from a prepared state and a theorem named `blank_if_entry`. That theorem assumes the measured entrance on the actual blank orbit. The blank transient, minimal period and earliest onsets are established numerically. The [propagation argument](data/frontier/lean/Propagation.lean) verifies a packed period, its translated reset and unbounded continuation. The included physical walker and its dependencies match [TurmiteLean at d14ae5c](https://github.com/lcww1/turmite-lean/tree/d14ae5c7567d08bc5ef3bb40e6aa8a251edbf67f/TurmiteLean) byte for byte.

In a fresh checkout, with the pinned Lean toolchain available, run the following commands. The kernel audit writes into a fresh directory.

```sh
cd data/frontier/lean
lake build
lake env python3 kernel.py kernel-recheck Propagation $(sed 's/^import //' AllCases.lean) AllCases
```

[Combined imports](data/frontier/lean/AllCases.lean) · [Axiom report](data/frontier/lean/axioms.txt) · [Kernel exit records and module digests](data/frontier/lean/kernel)

## Rebuilding the edition

Run `python3 tools/build_frontier.py`, followed by the shape index, coverage, problems, claims and sitemap builders. The cards use [period traces](data/traces), the [plate renderer](tools/render.py) and the existing shape comparison. The edition retains the original volunteer comparisons and their dates. The [claim table](data/claims.csv) and [evidence table](data/evidence.csv) distinguish numerical checks from conditional Lean propagation.
