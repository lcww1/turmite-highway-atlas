# Six reference lengths from one suffix and all 924 orders of period 1,132

[Download the six rules](https://lcww1.github.io/turmite-highway-atlas/period1132.html#shared) · [Follow one branch](https://lcww1.github.io/turmite-highway-atlas/period1132.html#parent17) · [Explore all orders](https://lcww1.github.io/turmite-highway-atlas/period1132.html) · [Check the proofs](#reproduction)

[The next study resolves the minimum for A, extends all seven shortest unwrapped suffixes through eighteen and proves an exchange criterion.](PERIOD1212.md)

## Three extensions through seventeen

All three [minimum unwrapped suffixes through reference sixteen](PERIOD1052.md) extend to seventeen without changing any of their 205 or 206 choices. Each row below gives **six primitive blank starts** with least periods **892, 972, 1,052, 1,132, 1,212 and 1,292**. Reference length controls the highway template. Actual rule words are longer.

For a reference $n$ from 12 to 17, take six copies of $L^{n-2}RL$ and remove the last three letters. Attach the shared suffix and optionally any number $k$ of right turns. With suffix length $s$, this gives a rule of length $6n-3+s+k$. The Lean proof linked in each row covers all six references for every $k \ge 0$.

| Plate | Kept | Appended letters | Added | Suffix | Order at 17 | Path | Pose | Full | Proof starts |
|---|---:|---|---:|---:|---:|---:|---:|---:|---:|
| [A](data/family-24/period-1132/ExtendA/plate.png) | 205 | `RLRLRRLLRRLLLRRLLLRRRLRLRLLLLLRLRRL` | 35 | 240 | 880 | 385,176 | 385,177 | 385,178 | [386,118](data/family-24/period-1132/SixA.lean) |
| [B](data/family-24/period-1132/ExtendB/plate.png) | 206 | `LRLRLRLRRRLLLLRLRLLLRLLRRRL` | 27 | 233 | 368 | 365,743 | 365,744 | 366,292 | [366,732](data/family-24/period-1132/SixB.lean) |
| [C](data/family-24/period-1132/ExtendC/plate.png) | 206 | `LLRLRRLLLLLLLRLLRLLRRLRLLR` | 26 | 232 | 79 | 283,620 | 283,621 | 284,353 | [284,761](data/family-24/period-1132/SixC.lean) |
| [C1](data/family-24/period-1132/ExtendC1/plate.png) | 206 | `LLLLRLLRLLLLLRRRRLLLRRLLLL` | 26 | 232 | 95 | 310,836 | 310,837 | 311,577 | [311,977](data/family-24/period-1132/SixC1.lean) |
| [C2](data/family-24/period-1132/ExtendC2/plate.png) | 206 | `LLLLRLLRLLLLLRRRRLLLRRLLLR` | 26 | 232 | 95 | 311,096 | 311,097 | 311,837 | [312,237](data/family-24/period-1132/SixC2.lean) |
| [C3](data/family-24/period-1132/ExtendC3/plate.png) | 206 | `LLLLRLLRLLLLLRRRRLLRRLLLLL` | 26 | 232 | 95 | 310,836 | 310,837 | 311,577 | [311,977](data/family-24/period-1132/SixC3.lean) |
| [C4](data/family-24/period-1132/ExtendC4/plate.png) | 206 | `LLLLRLLRLLLLLRRRRLLRRLLLLR` | 26 | 232 | 95 | 311,096 | 311,097 | 311,837 | [312,237](data/family-24/period-1132/SixC4.lean) |
| [C5](data/family-24/period-1132/ExtendC5/plate.png) | 206 | `LLRLRRLLLLLLLRLLLLRRRLRLLR` | 26 | 232 | 79 | 283,628 | 283,629 | 284,361 | [284,769](data/family-24/period-1132/SixC5.lean) |
| [B1](data/family-24/period-1132/ExtendB1/plate.png) | 206 | `LRLRLRLRRRLRLRRLRLLLRLLRRL` | 26 | 232 | 368 | 365,735 | 365,736 | 366,284 | [366,724](data/family-24/period-1132/SixB1.lean) |

A follows [Case180x1](data/family-24/period-1052/Case180x1.lean), B follows [Case181x1](data/family-24/period-1052/Case181x1.lean) and C follows [Case181x2](data/family-24/period-1052/Case181x2.lean). The 205 or 206 retained letters begin just after the old 93-letter prefix. Read the [sampled rules](data/family-24/period-1132/sixth.csv) and [other exact continuations](data/family-24/period-1132/extra.csv) after their 99-letter prefixes to recover the new suffixes. B1 improves the sampled B construction by one letter. C1 and C3 provide an example of distinct rules with the same path onset, entrance and traversal.

The new suffix choices first affect the blank walk at the following clocks. The rank counts departures already made at that site. Letter numbers start at one.

| Branch | First added letter | Earlier departures | Move | Cell | Incoming heading |
|---|---:|---:|---:|---|---|
| A | 305 | 304 | 219,605 | (5, −4) | East |
| B | 306 | 305 | 187,109 | (3, −8) | West |
| C | 306 | 305 | 211,777 | (3, −8) | East |

The first table gives physical move counts for unpadded rules. Path compares position, pose adds heading and full adds the colour read before departure. The proof starts at a recognised block entrance. All maps and traces keep the original blank-start orientation. A separate canonical drawing identifier lets the atlas group rotated drawings.

[![The order-95 highway of branch C3](data/family-24/period-1132/ExtendC3/plate.png)](https://lcww1.github.io/turmite-highway-atlas/period1132.html#shared)

### Two excursions in either order

C1 and C3 differ only at the 325th and 327th letters. At move 276,085 they take different turns at $(3,-8)$. One takes an 8-move closed walk and then a 648-move closed walk. The other takes the same walks in reverse order. A further move leaves both at $(3,-9)$ heading south at time 276,742 with **identical departure counts everywhere**. The same happens for C2 and C4.

[Swap.lean](data/family-24/period-1132/Swap.lean) proves separation at 276,086 and reunion at 276,742 for any two rules agreeing respectively with these 327-letter prefixes. The [step comparison](data/family-24/period-1132/exchange.csv) verifies the excursion order by direct simulation. [Compare the routes](https://lcww1.github.io/turmite-highway-atlas/period1132.html#exchange17). Equal counts do not by themselves imply identical futures if the rules disagree again.

## How many letters are necessary?

The [branching simulator](data/family-24/period-1132/tree.cpp) uses unreduced departure counts. At a cell's first request for an unspecified letter it tries both choices. It checks the whole forward region for the target's raw entrance. At a deadline we [check every future translate](data/family-24/period-1132/resolve.cpp) for a different primitive highway or resume branching with a larger time allowance. Every one of the $2^{26}$ possible added strings has an outcome for each root. A terminal prefix of length $j$ accounts for $2^{26-j}$ strings.

| Branch | Target strings | Period 900 strings | Need another letter | Distinct competing prefixes |
|---|---:|---:|---:|---:|
| [A](data/family-24/period-1132/tAd26.csv) | [0](data/family-24/period-1132/tAd26success.csv) | 433 | 67,108,431 | [185](data/family-24/period-1132/tAd26out.csv) |
| [B](data/family-24/period-1132/tBd26.csv) | [1](data/family-24/period-1132/tBd26success.csv) | 888 | 67,107,975 | [358](data/family-24/period-1132/tBd26out.csv) |
| [C](data/family-24/period-1132/tCd26.csv) | [6](data/family-24/period-1132/tCd26success.csv) | 20,564 | 67,088,294 | [2,813](data/family-24/period-1132/tCd26out.csv) |

B and C require exactly **26 added choices** for this unwrapped entrance. The depth-26 data placed A between 27 and 35. [The deeper search settles the minimum.](PERIOD1212.md#the-minimum-for-a) The lower bounds concern only these retained prefixes and the tested raw entrance. The [sample ledger](data/family-24/period-1132/shared-runs.csv) records 12,582,912 trials with possible repeats. Only the complete depth-26 trees support negative results.

**Writing a cyclic word can save letters.** C3's final five left turns already occur at the start of every reference word. [CutC3](data/family-24/period-1132/CutC3.lean) verifies the shortened rules with one common **227-letter suffix**, of lengths 296, 302, 308, 314, 320 and 326. [CutB1](data/family-24/period-1132/CutB1.lean) and [CutA](data/family-24/period-1132/CutA.lean) each save one letter. The [shortest spellings](data/family-24/period-1132/cuts.csv) reproduce the particular recorded prefixes under cyclic reading. Other histories may admit shorter spellings. Padding uses the entire unwrapped suffix.

## Why the competing highways persist

The competing drawing has **21 right turns per block**. For the ordinary two-block period the displacement in local coordinates is $(2,2)$. Group locations by diagonal $y-x$ and parity of $x$. [Twenty.lean](data/family-24/period-1132/Twenty.lean) proves the full count profile for each class for every $n \ge 6$, independently of the split. The maximum on diagonal 1 is exactly $4n$ departures. The target family has 29 right turns per block and needs the first $6n-3$ letters. Both prefixes begin with the same periodic spelling.

[Lift21.lean](data/family-24/period-1132/Lift21.lean) gives a sufficient entrance test. At each protected cell, count earlier departures by summing one period's visits over its positive translates by $(2,2)$. Compare that number modulo the actual word length and modulo the reference length with the two tapes in the specified frame. Once the entrance and the first $4n$ turns agree, the trajectory follows the template forever. The ordinary least period is $56n-52$. For a split fixed by the flip it is $28n-26$ with half the displacement.

Either way the magnitude of each coordinate of a hypothetical displacement over $80n-68$ moves would be $(80n-68)/(28n-26)$. This is strictly between 2 and 3. [Separation.lean](data/family-24/period-1132/Separation.lean) rules out even an eventual path period of that length, in any direction.

| Reference | Competing period | Fixed letters | Full onset | Verified entrance | Split | Excluded period |
|---|---:|---:|---:|---:|---|---:|
| 15 | [788](data/family-24/period-1052/Block788/plate.png) | 259 | 186,315 | [186,834](data/family-24/period-1132/Rival788.lean) | (0, 0, 1) | 1,132 |
| 16 | [844](data/family-24/period-1052/Block844/plate.png) | 293 | 201,810 | [202,274](data/family-24/period-1132/Rival844.lean) | (0, 12, 0) | 1,212 |
| 17 | [900](data/family-24/period-1132/Rival900/plate.png) | 329 | 354,013 | [354,397](data/family-24/period-1132/Rival900.lean) | (14, 13, 0) | 1,292 |

Each Lean witness covers **every cyclic spelling agreeing on the indicated number of letters**, including longer continuations. [The three prefixes](data/family-24/period-1132/rivals.csv) are finite blank calculations. The earlier study used a different observation phase to prove the first two exclusions.

We also replayed [all 8,569 matching terminal prefixes](data/family-24/period-1132/entrances.csv) across the three searches. The [independent classifier](data/family-24/period-1132/identify.cpp) reconstructs the 42 right-turn gaps, recovers the two ordered triples and checks the complete unwrapped front in the physical frame at both aligned starts following full onset. Some fronts agree only at the second start. Each table row counts pairs up to the block flip within that tree. Rows in the data refer to one-based entries in the named terminal file.

| Reference | Tree | Period | Prefixes | Second start needed | Split pairs |
|---:|---|---:|---:|---:|---:|
| 15 | 15 | 788 | 2,783 | 48 | 89 |
| 16 | 180 | 844 | 436 | 1 | 44 |
| 16 | 181 | 844 | 1,994 | 94 | 69 |
| 17 | A | 900 | 185 | 6 | 30 |
| 17 | B | 900 | 358 | 5 | 25 |
| 17 | C | 900 | 2,813 | 8 | 33 |

The [reference-fifteen tree](data/family-24/period-972/locked.csv) contributes 2,783, the [180](data/family-24/period-1052/t180d26out.csv) and [181](data/family-24/period-1052/t181d27out.csv) trees contribute 2,430, and the new trees contribute 3,356. All second starts pass. These are computational checks. Only the three representative blank entrances above have individual Lean certificates in this study. The four period-3,912 exceptions at sixteen remain a [separate case](PERIOD1052.md#competing-highways).

## All 924 orders at reference fifteen

The two blocks use $(a,b,c)$ and $(10-a,11-b,13-c)$. Index the 1,848 phases by $j=168a+14b+c$. Each order pairs $j$ with $1847-j$. Two orders, 476 and 489, were known from earlier transfers. We obtained the other **922** from blank and selected a fresh witness for each of the 924. This brings the total at references five through fifteen to **3,289 cyclic orders**.

[All1132](data/family-24/period-1132/All1132.lean) proves every phase at every primitive rule length $M \ge 387$. Its second theorem allows an arbitrary $k$-letter payload at length $388+k$ for each order. The [length analysis](data/family-24/period-1132/lengths.csv) accounts for earlier cyclic spellings. Orders 610 and 859 require length 387 to begin their continuous range for the selected histories. Finding an optimal common length across all histories remains open.

The [primary rules](data/family-24/period-1132/fixed15.csv) range from 138 to 387 letters. Their path onsets run from 18,072 to 212,815. The [approaches](data/family-24/period-1132/visits.csv) make 169 trips each. The prescribed order occurs exactly 529 times. The inlet and exit pair counts agree in 919 cases. The exceptions are orders 318, 841, 869, 908 and 911. [Observe the differences](https://lcww1.github.io/turmite-highway-atlas/period1132.html#boundary) or download the [entrance counts](data/family-24/period-1132/gates.csv) and [exterior counts](data/family-24/period-1132/collar.csv).

The [discovery ledger](data/family-24/period-1132/runs.csv) records 136,096,768 sampled trials, with possible overlap. The accelerator caches the blank trajectory up to the first missing read. Deadlines, finite grids and selection limits make this an incomplete search. Independent blank replays validate the [selected results](data/family-24/period-1132/sources.csv).

## Reproduction

Use Python 3.12 or later with assertions enabled, a C11 compiler and a C++17 compiler. From the atlas root run

~~~sh
atlas="$PWD"
study="$atlas/data/family-24/period-1132"
python3 -B tools/verify_period1132.py --blank --jobs 4
python3 -B tools/evidence.py 1132/610
python3 -B data/family-24/realisation/target.py 15 3 7 8 --length 387
~~~

In a fresh scratch checkout of [TurmiteLean at 56b2de76](https://github.com/lcww1/turmite-lean/tree/56b2de7639d43bfc49d7fc929bc225a9afd0a76f), run `sh "$study/build.sh" 4` with Lean 4.34.1. This regenerates the certificate sources, compares them and replays the [modules](data/family-24/period-1132/modules.txt) in the [kernel](data/family-24/period-1132/kernel.txt). The earliest onset counts and tree coverage are separate computations. The validated Golly bridge covers words up to eight letters, so these long words use independent native implementations.

The optional discovery replays take fresh output directories. The second needs macOS and Metal.

~~~sh
python3 -B "$study/replicate1132.py" tree tree-replay 6
python3 -B "$study/replicate1132.py" metal sample-replay 6
~~~

[Universal blank reachability](OPEN_PROBLEMS.md#op-04--can-every-order-in-the-24-edge-family-start-from-blank) remains open.
