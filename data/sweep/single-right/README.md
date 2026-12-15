# When a translated path starts to reproduce its colours

**14 December 2026 · single-right blank starts, lengths 7–65**

The word of length `n` is `L^(n−2)RL`. The head starts at the origin facing north on colour 0. Each move reads the old colour, turns, increments the colour modulo `n`, then moves. East and north increase x and y. Heading codes 0, 1, 2, 3 mean N, E, S, W. Clock 0 is the initial state.

## Two kinds of result

**Computational finding.** All 58 ordinary lengths 7–64 have least path period `56n−52` and diagonal drift with both components of magnitude 2. The known exceptional length 65 gives `80n−68 = 5132`. In all 59 runs, the earliest pose clock is one move after the earliest position clock. The incoming colour can take longer to agree. These finite records come from guarded simulation and exact witness checks. Individual blank starts require their own Lean proof to count towards the formal classification.

**Lean theorem.** For any literal word on blank, a path repeating by a nonzero translation D after p positive steps from clock T has the same period and drift for full events by clock `T + (2(T+p)+1)p`. This is a coarse universal bound. The exact criterion is sharper. At clock T compare the tape at every site c with the tape at c+D at T+p. Once the path translates, each such pair increments together or stays unchanged. Since increment is a permutation of the colours, equality is invariant. The incoming headings agree from T+1, and they cannot agree already at a positive earliest path onset T. From T+1 onward the only obstructions to matching full events are visits to the fixed set of mismatched pairs. The last such visit determines the full onset as the following clock. If none occurs the full onset is T+1.

For the single-right word, any right departure after heading agreement would identify the old colour on both sides. Mismatched sites are therefore left-only throughout the pose tail. Their distinct colours cannot both avoid the unique right colour for more than `n−2` visits. This bounds visits at a site, irrespective of how far apart they occur. The proof uses a countdown to the right colour for each member of the pair.

The Lean source [Onset.lean](Onset.lean) proves these statements. In particular `events_iff`, `moving_path_events`, `mismatch_left` and `mismatch_visits` require no observations from this table. [OnsetAudit.lean](OnsetAudit.lean) lists the checks. The proof was compiled with Lean 4.34.1, replayed by leanchecker and audited for axioms. It is independent of the long scalar proof campaign.

## The anomalous delay at n = 52

The sole lag longer than one period is at n = 52. Its period is 2,860 and drift is (2,2).

| First repeating observation | Clock |
|---|---:|
| Position | 7,738,665,438 |
| Position and incoming heading | 7,738,665,439 |
| Position, incoming heading and old colour | 7,738,669,530 |

From the pose onset only three sites contribute discrepancies.

| Site | Visits | First colour pair | Last colour pair | Final mismatched clock |
|---|---:|---|---|---:|
| (340,680) | 6 | 40,39 | 45,44 | 7,738,666,724 |
| (344,681) | 49 | 51,0 | 47,48 | 7,738,667,963 |
| (345,682) | 49 | 1,0 | 49,48 | 7,738,669,529 |

The last visit to (345,682) falls in cycle 1, phase 1,230 when counted from the pose onset with cycle numbers beginning at zero. The next visit there would have read 50 against 49, forcing different turns. There is no such visit on the translated tail. Across the 59 runs there are 1,874 mismatched visits to 197 sites, counting sites separately for each rule. All pass the site budget and non-return checks.

## Implications for the proof campaign

The [original queue](queue.csv) covers 51 lengths below 65 that were outstanding at the beginning of the campaign. The target ledger endpoints total 276,903,771,791 physical steps or 9,369,528,704 completed rights. Stopping at the earliest path onset instead could remove at most 61,626 rights (0.000658%). Stopping at the earliest full-event onset could remove 60,740. Neither clock necessarily supplies the entrance conditions needed by the existing proof. These figures are upper bounds on potential savings at those clocks.

Deleting each complete four-left loop between consecutive rights gives the same cyclic sequence of 42 rights and 26 remaining left turns in every ordinary case. The exceptional control has 58 rights and 34 remaining left turns. This is a comparison of cyclic words. It does not imply equal visited sets, identical colour tapes, or equal starting phases.

## Evidence and methods

* [all.csv](all.csv) gives ledger clocks, physical state, period, drift, earliest onsets, completed right counts, nonzero-cell bounding rectangles at the ledger clock, number of departure sites in the period starting there, and number of colour comparisons on forward rays. These site counts depend on the choice of period boundary.
* [mismatch-onsets.csv](mismatch-onsets.csv) and [mismatch-sites.csv](mismatch-sites.csv) describe all visited obstructions after heading agreement. Columns `a` and `b` compare the current observation and the translated one a period later. Unvisited tape discrepancies are excluded.
* `traces/N.csv` records a complete period beginning at the full-event clock. `traces/boundary-N.csv` runs from one step before the earliest path agreement through one period after the full clock, inclusive.
* [low.cpp](low.cpp) replays from blank twice with distinct state representations. One traversal counts physical steps with true colours and skips whole four-left circuits. The other counts right turns using ordered countdowns and a linear address. Both must agree on the ledger head, clock, right count and every board entry. Guards reject contact with the edge of the 8192 by 8192 window.
* A direct one-period traversal checks head drift, direction, right count and primitivity. For each departure site and each nonnegative forward translate, it compares the initial colour with the colour one period later at the next translate. Outside the guarded boards both colours are zero. Agreement allows induction over all future periods. Inverse physical moves then recover each last failed comparison of position, pose and complete event. The inverse must reconstruct the entire original board.
* [check.py](check.py) independently reads the short traces. It checks every move, colour update, first failure, period primitivity, endpoint and cyclic turn skeleton. It also derives the colour at each phase from repeated visits to the same site earlier in the cycle and visits on the forward ray in previous cycles. Far enough along the translated path all such sites started blank.
* [mismatches.py](mismatches.py) checks constant colour differences, the per-site countdown bounds and the absence of any later translated visit to a mismatched site.

The finite replay covered 278,089,724,536 steps to the 59 ledger endpoints and took 271.02 user CPU seconds on the research host. [compute-time.txt](compute-time.txt) contains the measurement. The two traversals share a C++ translation unit and conventions. The Python reader is a separate implementation of the witness checks and does not replay the entire transient.

## Reproduction

The reference ledger [entrances.csv](entrances.csv) contains the first 59 entries of `docs/single_right_blank_data/entrances.csv` at [turmite-lean 199f05b](https://github.com/lcww1/turmite-lean/tree/199f05bdafdbfa1d394fc09fb5afe79b355bbbcd). [known.csv](known.csv) holds the exact 23 previously recorded onset triples used for comparison. The n7–16 rows are from `data/highways.csv`, and n17–28 from the blank entries in `data/single-right/extended/certificates.json` at [the Atlas reference revision](https://github.com/lcww1/turmite-highway-atlas/tree/59de44e0a0ede5b3f910556ffd12ec540877a132). The n65 control is from `docs/single_right_blank_data/exception_onsets.csv` at the Lean revision above.

Run within the appropriate research-job wrapper on the managed host. The short checks require only Python 3.

```sh
python3 check.py
python3 mismatches.py
```

For a full independent replay, create a fresh output directory with sufficient space for the two tapes in memory.

```sh
mkdir -p rerun/traces
c++ -std=c++17 -O3 low.cpp -o rerun/replay
rerun/replay 7 65 rerun/traces < entrances.csv > rerun/all.csv
python3 check.py rerun
python3 mismatches.py rerun
cmp all.csv rerun/all.csv
cmp mismatch-sites.csv rerun/mismatch-sites.csv
cmp mismatch-onsets.csv rerun/mismatch-onsets.csv
diff -qr traces rerun/traces
```

To verify the general onset theorem, place `Onset.lean` in `TurmiteLean/Highways/SingleRight/` of a fresh checkout of the Lean revision. Run from that checkout with the matching toolchain, substituting the audit script location.

```sh
lake build TurmiteLean.Highways.SingleRight.Onset
lake env leanchecker --verbose TurmiteLean.Highways.SingleRight.Onset
lake env lean /path/to/OnsetAudit.lean
```
