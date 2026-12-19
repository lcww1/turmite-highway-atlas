# Five reference lengths and all 715 period-1,052 orders

[Download the five rules](https://lcww1.github.io/turmite-highway-atlas/period1052.html#shared) · [Try a continuation](https://lcww1.github.io/turmite-highway-atlas/period1052.html#choices16) · [Explore all 715 orders](https://lcww1.github.io/turmite-highway-atlas/period1052.html) · [Reproduction](#reproduction)

[All three minimum unwrapped continuations now extend through seventeen.](PERIOD1132.md)

## Five references

Both [suffixes from reference fifteen](PERIOD972.md#four-references) extend to reference sixteen, least period **1,212**. Keep all 180 or 181 letters, in order. The first request for a further letter comes at the same cell, (3, −8), at different times and with opposite headings.

| Prior choices | First new rank | Move from blank | Heading | Shortest unwrapped successes |
|---:|---:|---:|---|---:|
| 180 | 273 | 124,629 | East | 1 |
| 181 | 274 | 129,737 | West | 2 |

Each shortest continuation uses **25 further choices**. All three rules below advance by (−2, 2) every 1,212 moves. The first reaches split (2, 11, 14). The others reach (2, 10, 14) at very different clocks.

| Kept | Added letters | Order | Rule length | Path onset | Full read onset | Proved from | Joint proof |
|---:|---|---:|---:|---:|---:|---:|---|
| 180 | `RRLRLLRRRRRLRLRRLRRRLLLRR` | 569 | 298 | 251,217 | 251,814 | 252,114 | [Top180](data/family-24/period-1052/Top180.lean) |
| 181 | `RRLLRLRLRRRLLRRRLLLLLRRRR` | 554 | 299 | 184,591 | 185,196 | 185,496 | [Top181](data/family-24/period-1052/Top181.lean) |
| 181 | `RRLLLLRRRLRRLLRLLRLRRLRLR` | 554 | 299 | 283,227 | 283,832 | 284,132 | [Twin](data/family-24/period-1052/Twin.lean) |

[![One period and twelve repeats of order 569](data/family-24/period-1052/Case180x1/plate.png)](https://lcww1.github.io/turmite-highway-atlas/period1052.html#shared)

Let $P_n$ be six copies of $L^{n-2}RL$ with the final three letters removed. Its length is $6n-3$. Let $S$ be one of the retained suffixes below, with line breaks removed, and $A$ the corresponding addition from the table.

<details><summary>Both retained suffixes</summary>

**180 choices**

~~~text
RRRLLRLRLLLRRRRLLLRRRLRRLLRRLRRLLLLLLLLRRLRLLLRRRLLLLRRLRLRLLLLRRLRRLLLL
LRLLLLLLLRRLLLLRLLLRRLRRLRLLLRRLLLRRRRLRRRLRLRRLLLRLRLLRLRRLLLLLRRRLLRLL
LLLRRRRLLRLLLRRLRLRLLLLRRLLRRRRRLRLR
~~~

**181 choices**

~~~text
RRRLLRLRLLLRRRRLLLRRRLRRLLRRLRRLLLLLLLLRRLRLLLRRRLLLLRRLRLRLLLLRRLRRLLLL
LRLLLLLLLRRLLLLRLLLRRLRRLRLLLRRLLLRRRRLRRRLRLRRLLLRLRLLRLRRLLLLLRRRLLRLL
LLLRRRRLRRRRRRRLRRRLRLLLLLLRRLLRRLRLL
~~~

</details>

For every $k \ge 0$, the same $S$, $A$ and $k$ give primitive blank-start rules $P_n S A R^k$ at all five references. The five theorems in each joint proof cover every padding length. The theorem `unchanged` gives equality with the retained choices.

| Reference | Length from the 180-letter suffix | Length from the 181-letter suffix | Least period | Orders respectively |
|---:|---:|---:|---:|---|
| 12 | 274 + k | 275 + k | 892 | 265 in both |
| 13 | 280 + k | 281 + k | 972 | 11 in both |
| 14 | 286 + k | 287 + k | 1,052 | 115 in both |
| 15 | 292 + k | 293 + k | 1,132 | 489 and 476 |
| 16 | 298 + k | 299 + k | 1,212 | 569 and 554 |

The earlier entrances stay at moves 22,230, 115,283 and 46,650, followed by 217,575 or 231,227 at reference fifteen. At sixteen, the two initially sampled [examples](data/family-24/period-1052/fifth.csv) both reach order 554. One uses 32 more letters after the 180 and the other uses 28 after the 181. Their physical shifts are (−2, −2) and (−2, 2). See [Five180](data/family-24/period-1052/Five180.lean) and [Five181](data/family-24/period-1052/Five181.lean).

## Written letters and unwrapped choices

A departure rank counts earlier departures at the current cell. When the walker asks for a rank equal to the rule length, a literal word returns to its first letter. The unwrapped search instead supplies a further choice.

Append `LLLRLLLLLRLLLRLRLRR` to the 181-letter suffix. The resulting **200-letter common suffix** works at all five references. At sixteen, the 293-letter spelling supplies the last seven left turns from the beginning of the word. Writing them explicitly gives `LLLRLLLLLRLLLRLRLRRLLLLLLL`, a 26-choice continuation. All [eight lengths from 293 to 300](data/family-24/period-1052/wrap.csv) reproduce the same history. They reach order 479 at move 211,380, following a translated path from 210,435 and full readings from 211,080.

[Third.lean](data/family-24/period-1052/Third.lean) proves the five shortened words and, separately, the five fully written constructions with any amount of right-turn padding. Immediate right-turn padding of the 200-letter suffix would change the first wrapped read at sixteen.

## What the finite search proves

The [branching walk](data/family-24/period-1052/tree.cpp) simulates from blank and branches at the first use of each new rank. It tests every candidate entrance against all protected counts and empty continuation rays. By the [cutoff theorem](data/family-24/period-892/Cutoff.lean), after such an entrance no new free rank can be needed. The first seven added letters partition each census into 128 disjoint subtrees.

| Retained choices | Depth | Completions | Exact entrance | Competing highway | Need another choice |
|---:|---:|---:|---:|---:|---:|
| [180](data/family-24/period-1052/t180d26.csv) | 26 | 67,108,864 | 8 | 1,450 | 67,107,406 |
| [181](data/family-24/period-1052/t181d27.csv) | 27 | 134,217,728 | 32 | 6,184 | 134,211,512 |

Each terminal prefix of length $j$ represents $2^{d-j}$ completions at depth $d$. There are [seven target prefixes](data/family-24/period-1052/t180d26success.csv) in the first tree and [24](data/family-24/period-1052/t181d27success.csv) in the second. The first tree reaches only order 569 within its depth. The second reaches 330, 479, 524, 554 and 569. The two depths differ, so the raw counts do not measure a relative success rate at equal depth. Every branch still running at 600,000 moves received a separate [ray check](data/family-24/period-1052/resolve.cpp). None remained unresolved.

The finite minimum is computational and specific to these two fixed prefixes and the exact unwrapped entrance test. It gives no lower bound on written rule length with cyclic wraparound, first path onset, or other ways of reaching this drawing. The [interactive tree](https://lcww1.github.io/turmite-highway-atlas/period1052.html#choices16) counts completions at each step.

## Competing highways

A prefix can predetermine every future turn before the next unknown rank is ever read. The two searches found [436 such prefixes](data/family-24/period-1052/t180d26out.csv) after the 180 choices and [1,998](data/family-24/period-1052/t181d27out.csv) after the 181. Four in the latter group give period 3,912. The rest give 844.

[Shield.lean](data/family-24/period-1052/Shield.lean) proves the following test. Compare a start state with the state one proposed period later. Check the translated head position and equal heading. On a finite list of distinct cells, the total increase in departures must equal the whole period. This accounts for every move. On the forward rays through these cells, compare the initial raw counts with the later counts shifted by one repeat. The blank exterior closes the infinite rays. Induction now gives the entire future and a strict bound on every rank ever read.

The horizontal drift restricts shorter possible lags. For the two- and four-cell shifts here, a shorter period would force a half-period translation. A checked intermediate state rules it out. Finally, the speed identity excludes the desired target period at **any** later starting clock. This argument applies to every word agreeing on the specified initial ranks, even if it wraps to supply them.

| Fixed ranks | Least period | Drift | Path onset | Full read onset | Proved from | Excluded period |
|---:|---:|---|---:|---:|---:|---:|
| 259 | [788](data/family-24/period-1052/Block788/plate.png) | (2, −2) | 186,037 | 186,315 | 186,323 | [1,132](data/family-24/period-1052/Block788.lean) |
| 293 | [844](data/family-24/period-1052/Block844/plate.png) | (2, −2) | 201,805 | 201,810 | 201,811 | [1,212](data/family-24/period-1052/Block844.lean) |
| 299 | [3,912](data/family-24/period-1052/Block3912/plate.png) | (−4, −4) | 198,576 | 198,605 | 199,198 | [1,212](data/family-24/period-1052/Block3912.lean) |

The first example comes from the prior reference-fifteen tree. Lean certifies these three entire branches, including the [literal spellings](data/family-24/period-1052/Competing.lean). The other blocked prefixes have computational certificates. The first two plates share the previously reported [20-edge drawing](shapes/91bc7006e78512e53b53.html). The third uses the [44-edge drawing](shapes/ea8722f0ede9ff9664c5.html). No new drawing or external priority is claimed.

## All 715 orders at reference fourteen

The two blocks have square counts $(a,b,c)$ and $(9-a,10-b,12-c)$. The index $j=143a+13b+c$ runs from 0 to 1,429. Pairing $j$ with $1429-j$ gives 715 cyclic orders. Five appeared in [earlier transfers](data/family-24/period-892/extend.csv). All 710 outstanding orders now have blank-start proofs. References five through fourteen together cover **2,365 orders** on the [24-edge drawing](FAMILY24.md).

[All1052.lean](data/family-24/period-1052/All1052.lean) proves that any of the 1,430 phases occurs from blank for some primitive word of every specified length $M \ge 335$. A second theorem lets the user choose $k$ letters freely at length $339+k$ for each order. [Order 160](https://lcww1.github.io/turmite-highway-atlas/period1052.html#pick-160) reads 338 ranks. The theorem `narrow160` checks the cyclic spellings at 335, 336 and 337. The [length calculation](data/family-24/period-1052/lengths.csv) finds no common shorter length preserving all these recorded approaches. Different histories could lower the bound.

The [primary words](data/family-24/period-1052/fixed14.csv) range from 114 to 335 letters. First periodic positions begin between 13,609 and 201,524 moves. The proved entrances range from 14,411 to 202,839. [Order 636](https://lcww1.github.io/turmite-highway-atlas/period1052.html#pick-636) and [order 552](https://lcww1.github.io/turmite-highway-atlas/period1052.html#pick-552) give the extremes.

Every primary approach makes 157 trips through the protected region. All match the prescribed inlet and exit totals. Exactly 390 match the inlet order, and 708 match the counts of inlet–exit pairs. The seven exceptions to the pairing counts are 284, 340, 361, 470, 483, 504 and 647. Compare [order 284](https://lcww1.github.io/turmite-highway-atlas/period1052.html#pick-284) with its prescribed schedule. The [boundary records](data/family-24/period-1052/visits.csv), [two entrance phases](data/family-24/period-1052/gates.csv) and [exterior counts](data/family-24/period-1052/collar.csv) distinguish measured clocks from prescribed alternatives.

The [search ledger](data/family-24/period-1052/runs.csv) records 139,216,896 sampled trials, with possible overlaps. Some runs simulate the common prefix once before testing continuations. Screens can discard trajectories at the boundary or deadline, suppress common orders or limit repeated candidates. They support no negative conclusion. Each [selected word](data/family-24/period-1052/sources.csv) was checked independently from blank. Order 12 reuses a spelling from the earlier transfers with another certificate for the same measurements.

## Reproduction

Run these commands from the atlas root with Python 3.12 or newer, assertions enabled and C11 and C++17 compilers.

~~~sh
atlas="$PWD"
study="$atlas/data/family-24/period-1052"
python3 -B tools/verify_period1052.py --blank
python3 -B tools/evidence.py 1052/160
python3 -B data/family-24/realisation/target.py 14 1 1 4 --length 335
~~~

In a fresh scratch checkout of [TurmiteLean at 56b2de76](https://github.com/lcww1/turmite-lean/tree/56b2de7639d43bfc49d7fc929bc225a9afd0a76f), use Lean 4.34.1 and run `sh "$study/build.sh" 4`. This regenerates the certificates, compares the sources and checks all [763 modules](data/family-24/period-1052/modules.txt) by [kernel replay](data/family-24/period-1052/kernel.txt). Lean proves propagation, entry, leastness, primitivity and the stated prefix obstructions. The earliest onset measurements and exhaustive search counts are separate computations. Golly’s validated bridge covers one to eight literal letters. The longer spellings here use independent native implementations.

To repeat the expensive finite tree search or the optional Metal discovery runs, choose fresh output directories. The second command needs macOS and Metal.

~~~sh
python3 -B "$study/replicate1052.py" tree tree-replay 6
python3 -B "$study/replicate1052.py" metal sample-replay 6
~~~

[Universal blank reachability](OPEN_PROBLEMS.md#op-04--can-every-order-in-the-24-edge-family-start-from-blank) remains open.
