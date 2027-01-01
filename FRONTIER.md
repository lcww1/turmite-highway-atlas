# 1,244 highways from the GPU frontier

[Browse the latest 406 plates](https://lcww1.github.io/turmite-highway-atlas/index.html?view=hundred-billion#catalogue) · [Compare all three clocks](https://lcww1.github.io/turmite-highway-atlas/frontier.html#clocks) · [Explore 118 added drawings](https://lcww1.github.io/turmite-highway-atlas/shapes.html?set=hundred-billion#browse) · [Reproduce the analysis](tools/frontier_yield.py)

The M5 Pro search to **100 billion moves** found 406 highways among the 20,493 sixteen-letter rules carried forward from ten billion. Two independent walks from blank establish the three clocks and entrance. Lean proves that each highway continues indefinitely **given that entrance**. The [campaign sign-off](data/frontier/hundred-billion/signed.json) covers every input.

The [20,087 other outcomes](data/frontier/hundred-billion.csv) are finite observations at 100 billion moves. Independent mathematical results already exclude highways for 91 of those words. That leaves **19,996 open in this cohort** as of 1 January 2027. The whole [ledger](data/coverage/by-length.csv) covers a wider population of 65,535 words across lengths 1–16.

## What the extra moves bought

Of the 406, **123 draw a shape absent from the [preceding atlas](https://github.com/lcww1/turmite-highway-atlas/tree/5562840ebd31970ee6fb1b18991a8433da4ccef3)**. Another 236 follow a new order on a known drawing. The remaining 47 connect new rule spellings to known orders. Collapsing duplicates gives 213 drawings and 379 orders within the batch, including **118 added drawings and 349 added orders**. Of those new orders, 227 belong to older drawings. The index now has 1,029 drawings and 1,933 orders. These comparisons establish novelty within the illustrated catalogue. Historical priority remains open.

* **Rare geometry.** Just one of the new rules represents each of 114 added drawings. Drift is diagonal for 361 rules, axial for 19 and oblique for 26. The 208 distinct least periods include 54 absent from the previous plates. The longest is [40,596](rules/16/LRLLLRLLRLLRRRRL.md).
* **Three clocks still matter.** Heading settles one move after position in all 406 cases. The colour read settles later in 267 cases. The extra delay exceeds one period for [LLLRLLRLRRRRLLRR](rules/16/LLLRLLRLRRRRLLRR.md) and [LLRRRLLLLRRLRRRR](rules/16/LLRRRLLLLRRLRRRR.md). The maximum delay after pose is [1,463 moves](rules/16/LRLRRLRLLRLLLRLR.md). A detector that stops at steady drift misses this distinction.
* **Late discoveries.** [LRLLRRLRLLRRLLRL](rules/16/LRLLRRLRLLRRLLRL.md) adds a drawing with full onset at 98,348,076,994. The latest full onset is [LLRLRLRRLLRLLRLL](rules/16/LLRLRLRRLLRLLRLL.md) at 99,197,628,566. A cutoff at 50 billion would have missed 147 of the 406 and 39 of the 118 drawings.

| Full onset, billions of completed moves | 10–20 | 20–30 | 30–40 | 40–50 | 50–60 | 60–70 | 70–80 | 80–90 | 90–100 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Highways | 103 | 68 | 45 | 43 | 36 | 37 | 31 | 23 | 20 |
| First appearance of an added drawing | 26 | 24 | 11 | 18 | 12 | 12 | 5 | 3 | 7 |

Intervals include their upper endpoint. A drawing counts once, in the first interval where it appears. These are retrospective onsets. Detection and verification can happen later.

### Cost and return

| Search | Inputs | Highways | Hit rate | Added drawings | Added orders | Trillion moves per highway | Trillion moves per added drawing |
|---|---:|---:|---:|---:|---:|---:|---:|
| [Ten billion](data/frontier/ten-billion.csv) | 20,877 | 384 | 1.84% | 124 | 329 | 0.537 | 1.66 |
| [100 billion](data/frontier/hundred-billion.csv) | 20,493 | 406 | 1.98% | 118 | 349 | 5.00 | 17.20 |

For comparability each rule contributes its last recorded move from blank, once. The sums of `physical_steps` and `steps` are 206.37 trillion and 2,029.14 trillion. This measure of search depth rose **9.30 times per highway** and **10.33 times per added drawing**. It omits duplicated work, restarts, independent replays and proof checking. The two searches used different hardware. These ratios cannot measure hardware speed or electricity costs.

The [run record](data/frontier/hundred-billion/run.json) spans **259.1 hours** from first Metal dispatch on 21 December to sign-off on 1 January. The 48 [GPU batches](data/frontier/hundred-billion/screen.csv) occupied a 212.6-hour interval and their stop clocks sum to 1,927.02 trillion moves. CPU work overlapped screening. Another **46.5 hours** elapsed after the last GPU batch, including 9.6 hours after sparse recovery ended. The verified compressed run archive occupies 4.10 GiB. The run records give no measured peak disk usage, energy or attributable CPU hours. The checkpoint restart after a storage disconnect matched all 16 overlapping billion-move milestones.

| Source of final measured pose | Highways | Finite observations |
|---|---:|---:|
| Metal | 291 | 18,877 |
| Sparse CPU replay | 115 | 1,210 |

All 1,616 board exits were accounted for. For 291 the Metal evidence already supplied a successful probe. The other 1,325 received sparse replay. **45 added drawings and 102 added orders occur only among the 115 sparse recoveries.** Dropping all board exits would discard real discoveries.

The [1,203 probes](data/frontier/hundred-billion/signals.csv) concern 1,166 rules. Of the 406 accepted cases, five required an earlier whole-period-aligned test block because the first board was too small. Both walks still started from blank. All 797 rejected proposals failed the translated future-ray check. They include 478 period-four signals. The [last 212 recoveries](data/frontier/hundred-billion/recoveries.csv) had six quiet endpoints and 206 failed proposals. For the latter, the recorded mismatch lay a median 42,604.5 translations along the ray, with a maximum of 130,866. A short run of apparently perfect repeats can therefore be misleading. The mismatch refutes the proposed continuation only.

### Where to spend the next search budget

The number of cells currently carrying a nonzero colour at ten billion moves was available before the run. A cell can return to zero, so this quantity differs from the number ever visited.

| Nonzero cells at ten billion | Rules | Highways by 100 billion | Added drawings represented | Sparse CPU replays |
|---|---:|---:|---:|---:|
| Under 1 million | 1,647 | 1 | 0 | 3 |
| 1 to under 10 million | 14,882 | 319 | 69 | 259 |
| 10 to under 100 million | 3,389 | 86 | 50 | 488 |
| 100 million or more | 575 | 0 | 0 | 575 |

One drawing occurs in both middle bands. The 10 to under 100 million group held 16.5% of inputs and represented 42.4% of added drawings, with a high CPU cost. The densest 575 supplied 208 of the last 212 recoveries. At the preceding horizon all 467 rules with at least 1% as many nonzero cells as moves at one billion also remained without a highway through 100 billion. The samples overlap. These patterns are retrospective and cannot justify permanent pruning. Even a rule with [only 9,962 nonzero cells](rules/16/LLRLRLLLRLRLLLLL.md) later reached a highway.

1. **Test the rejection step first.** On a retained sparse board, undo one candidate period and look for a specific unequal pair on a forward ray before commissioning a long blank replay. Benchmark against all 797 rejections and 406 successes, including the five board-limit cases. Require zero lost successes, retain witnesses, audit a sample of rejections from blank and keep the full independent checks and Lean proofs for every accepted case.
2. **Pilot 200 billion before committing to a trillion.** Exclude rules with independent impossibility proofs. Draw a seeded random sample across the 19,996 open words, with extra sampling in the two middle bands and controls in both tails. The equivalent bands at 100 billion use cut points of 10 million, 100 million and one billion nonzero cells, giving 1,560, 17,251, 466 and 719 words. Fix the sampling plan in advance and weight estimates by the population of each band. Preserve a separate uniform comparison. Record wall time, CPU replay hours, energy, peak storage and added drawings and orders per machine-day before deciding whether to expand.
3. **Pursue proofs alongside simulation.** Start with dense rules that repeatedly propose short periods and fail far along a ray. A recurring mechanism that forces those mismatches could settle whole families. The 91 existing exclusions show what a finite endpoint alone cannot establish.

Run `python3 tools/frontier_yield.py` from the repository root to recompute the comparisons and check the mismatch coordinates and colours against the published records. The [screen table](data/frontier/hundred-billion/screen.csv) joins the prior cell counts to the Metal batch, stop and boundary flag. The [endpoint table](data/frontier/hundred-billion.csv) retains detector fields even for rejected signals. Use its `outcome` column for the campaign result and the [ledger](data/coverage/rules.csv) for subsequent mathematical exclusions.

## Search history

Across all [1,244 frontier plates](https://lcww1.github.io/turmite-highway-atlas/index.html?view=frontier#catalogue) there are 539 drawings and 1,112 orders. The [375 frontier drawings](https://lcww1.github.io/turmite-highway-atlas/shapes.html?set=frontier#browse) are grouped by the release in which they first appeared. The first 454 cases and the next 384 together gave 399 drawings and 752 orders, adding 257 drawings and 716 orders to the [19 December index](https://github.com/lcww1/turmite-highway-atlas/tree/d697e37457dd1cbde5de6fd24dee7068aa41d6f5). The ten-billion campaign itself added 124 drawings and 329 orders relative to the [20 December ledger](https://github.com/lcww1/turmite-highway-atlas/tree/f3444a109a3af2b7a6dc8a97b37a84338c15063a).

| Stage | Rules | Highways | Finite only at the end of that stage |
|---|---:|---:|---:|
| Pilot | 8,192 | 63 | 8,129 |
| One billion, previously untouched | 17,342 | 338 | 17,004 |
| One billion, Radeon follow-up | 3,926 | 53 | 3,873 |
| Ten billion, M5 Pro | 17,997 | 370 | 17,627 |
| Ten billion, Radeon | 2,880 | 14 | 2,866 |
| 100 billion, M5 Pro | 20,493 | 406 | 20,087 |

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

Subsequent proofs exclude 91 of those 20,493 historical survivors. [Logarithmic growth](coverage-notes.html#paired-crossings) accounts for 17, [four-sided expansion](coverage-notes.html#four-edges) for one and [starting-room recurrence](coverage-notes.html#face-parity) for eight. The [positional transfer of Josh Miller’s homing theorem](coverage-notes.html#homing) adds 47 and the [extension to equality](coverage-notes.html#homing-equality) adds 18. That left 20,402 open before the 406 new highways.

The latest full onset was [LLLLRLLLRRLRRRRL](rules/16/LLLLRLLLRRLRRRRL.md) at 9,897,470,641 moves. For [LLRLRLLLLLRRRLLR](rules/16/LLRLRLLLLLRRRLLR.md), the position settles at 8,253,233,919 and the incoming heading one move later. The colour read takes a further 13,203 moves, more than five periods of 2,428.

## How a case qualifies

The GPU maintains a private finite board and turn history per word. A boundary stops that attempt before any move would leave the board. Displacement and periodic suffixes guide the search. No periodicity decision rests on a drift flag.

1. The [C++ checker](tools/replay.cpp) walks from the blank origin facing north, checks a whole period and the translated future rays, and walks backwards to locate the final mismatches. The [replay records](data/frontier/replays.csv) give the original successful probe clocks.
2. A [forward-only C walk](tools/check_window.c) and [independent checks](tools/replay_frontier.py) reproduce the trace, check the least heading period and compare the tape along forward translates. The position, pose and full clocks add incoming heading and then the colour read. There are 1,039,190 recorded departures across the 1,244 [cases](data/frontier/records.csv). The [independent receipts](data/frontier/independent.json) include the entrance pose, bounds and tape hashes.
3. The blank tape at the full clock agrees with the Lean entrance on every required forward ray. The [entrance table](data/frontier/entries.csv) accounts for 4,136,812 cell comparisons. Both tapes are zero beyond the enclosing rectangle along each ray. For the 391 one-billion follow-up highways, propagating the full trace to one billion moves also gives the measured position and heading.

Run these commands at the repository root with assertions enabled. The first check uses stored evidence. The two compiled walks rerun the numerical evidence. Omit the word to check all 1,244 with up to three workers. The largest case, [LRRLRRLLLLLRLRRL](rules/16/LRRLRRLLLLLRLRRL.md), crosses the default board limit. The optional flag below selects an 81,920-cell side and 64-bit indexing on a 64-bit host. Allow 6.25 GiB of virtual board space per worker plus scratch for snapshots.

```sh
python3 tools/verify_frontier.py
c++ -std=c++17 -O3 -DLARGE_BOARD tools/replay.cpp -o replay
cc -std=c11 -O3 -DLARGE_BOARD tools/check_window.c -o check_window
python3 tools/replay_frontier.py ./replay ./check_window LRRLRRLLLLLRLRRL
```

## Lean

Each [case](data/frontier/lean/Cases) proves continuation from a prepared state and a theorem named `blank_if_entry`. That theorem assumes the measured entrance on the actual blank orbit. The blank transient, minimal period and earliest onsets are established numerically. The [propagation argument](data/frontier/lean/Propagation.lean) verifies a packed period, its translated reset and unbounded continuation. The included physical walker and its dependencies match [TurmiteLean at d14ae5c](https://github.com/lcww1/turmite-lean/tree/d14ae5c7567d08bc5ef3bb40e6aa8a251edbf67f/TurmiteLean) byte for byte.

In a fresh checkout, with the pinned Lean toolchain available, run the following commands. The kernel audit writes into a fresh directory.

```sh
cd data/frontier/lean
lake build
lake env python3 kernel.py kernel-recheck Propagation $(sed 's/^import //' AllCases.lean HundredBillion.lean) AllCases HundredBillion AllFrontier
```

The [original campaign manifest](data/frontier/hundred-billion/certificates.json) binds every new rule to its trace and Lean source. Its [sign-off](data/frontier/hundred-billion/signoff.json) names the campaign's own [AllCases](data/frontier/hundred-billion/AllCases.lean). The atlas imports that byte-identical file as [HundredBillion](data/frontier/lean/HundredBillion.lean) so the [earlier 838 imports](data/frontier/lean/AllCases.lean) keep their name and hashes.

* 406 additions · [Axioms](data/frontier/hundred-billion/axioms.txt) · [Individual and campaign kernel records](data/frontier/hundred-billion/kernel) · [Renamed module check](data/frontier/hundred-billion/HundredBillion.json)
* 838 earlier cases · [Axioms](data/frontier/lean/axioms.txt) · [Kernel records](data/frontier/lean/kernel)
* All 1,244 · [Combined imports](data/frontier/lean/AllFrontier.lean) · [Combined kernel check](data/frontier/hundred-billion/AllFrontier.json)

## Rebuilding the edition

Run `python3 tools/build_frontier.py`, followed by the shape index, coverage, problems, claims and sitemap builders. The cards use [period traces](data/traces), the [plate renderer](tools/render.py) and the existing shape comparison. The edition retains the original volunteer comparisons and their dates. The [claim table](data/claims.csv) and [evidence table](data/evidence.csv) distinguish numerical checks from conditional Lean propagation.
