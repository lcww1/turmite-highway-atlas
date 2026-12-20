# 454 highways from the GPU frontier

[Browse the 454 plates](https://lcww1.github.io/turmite-highway-atlas/index.html?view=frontier#catalogue) · [Compare all three clocks](https://lcww1.github.io/turmite-highway-atlas/frontier.html) · [Explore 133 added drawings](https://lcww1.github.io/turmite-highway-atlas/shapes.html?set=frontier#browse)

All 454 literal 16-letter words had finite evidence only in the [19 December 2026 ledger](https://github.com/lcww1/turmite-highway-atlas/tree/d697e37457dd1cbde5de6fd24dee7068aa41d6f5). They give 231 drawings and 418 primitive traversal orders. Relative to that illustrated Shape Index, 133 drawings and 387 orders are additions. No historical priority assessment is implied.

| Stage | Rules | Highways | Finite only at the end of that stage |
|---|---:|---:|---:|
| Pilot | 8,192 | 63 | 8,129 |
| Previously untouched follow-up | 17,342 | 338 | 17,004 |
| Radeon follow-up | 3,926 | 53 | 3,873 |

The Radeon follow-up revisits pilot survivors, so the rows overlap. The [pilot](data/frontier/pilot.csv) used separate Metal and Radeon budgets and recorded 735 unresolved window exits. The [follow-up](data/frontier/endpoints.csv) reached a physical billion moves from blank for all 21,268 words, including wider runs and CPU replays. The 20,877 finite follow-up results leave eventual behaviour open. Only the successful cases enter the illustrated catalogue.

## How a case qualifies

The GPU maintains a private finite board and turn history per word. A boundary stops that attempt before any move would leave the board. Displacement and periodic suffixes guide the search. No periodicity decision rests on a drift flag.

1. The [C++ checker](tools/replay.cpp) walks from the blank origin facing north, checks a whole period and the translated future rays, and walks backwards to locate the final mismatches. The [replay records](data/frontier/replays.csv) give the original successful probe clocks.
2. A [forward-only C walk](tools/check_window.c) and [independent checks](tools/replay_frontier.py) reproduce the trace, check the least heading period and compare the tape along forward translates. The position, pose and full clocks add incoming heading and then the colour read. There are 301,422 recorded departures across the 454 [cases](data/frontier/records.csv). The [independent receipts](data/frontier/independent.json) include the entrance pose, bounds and tape hashes.
3. The blank tape at the full clock agrees with the Lean entrance on every required forward ray. The [entrance table](data/frontier/entries.csv) accounts for 555,846 cell comparisons. Both tapes are zero beyond the enclosing rectangle along each ray. For the 391 follow-up highways, propagating the full trace to one billion moves also gives the measured position and heading.

Run these commands at the repository root with assertions enabled. The first check uses stored evidence. The two compiled walks rerun the numerical evidence. Omit the word to check all 454 in parallel.

```sh
python3 tools/verify_frontier.py
c++ -std=c++17 -O3 tools/replay.cpp -o replay
cc -std=c11 -O3 tools/check_window.c -o check_window
python3 tools/replay_frontier.py ./replay ./check_window LLRRLRLRRLRLLLLL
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
