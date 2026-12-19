# One suffix at four references and all 540 period-972 orders

[Try the four rules](https://lcww1.github.io/turmite-highway-atlas/period972.html#shared) · [Explore 540 orders](https://lcww1.github.io/turmite-highway-atlas/period972.html) · [Test a continuation](https://lcww1.github.io/turmite-highway-atlas/period972.html#choices15) · [Reproduce the results](#reproduction)

[Both continuations now extend through reference sixteen.](PERIOD1052.md)

## Four references

Keep the [original 152 choices](PERIOD892.md#one-suffix-for-three-references) in their original order. At reference fifteen the forced prefix has 87 letters. From blank the walker first requests rank 239 at **move 92,253**, facing west at (3, −8). Two continuations give different orders of the same 24-edge highway.

| New letters | Added string | Order | Path onset | Full read onset | Proved entrance |
|---:|---|---:|---:|---:|---:|
| 28 | `LRLLLRRLRLRLLLLRRLLRRRRRLRLR` | [489](data/family-24/period-972/Branch1/plate.png) | 216,650 | 217,295 | 217,575 |
| 29 | `RRRRRRRLRRRLRLLLLLLRRLLRRLRLL` | [476](data/family-24/period-972/Shared15x265/plate.png) | 230,390 | 230,843 | 231,227 |

[![Order 489 at reference fifteen](data/family-24/period-972/Branch1/plate.png)](https://lcww1.github.io/turmite-highway-atlas/period972.html#shared)

The second row was found first, in a sample of 393,216 continuations. A subsequent exhaustive computation found the first row. It is the **unique shortest successful extension** for this prefix under the exact unwrapped entrance test. The two strings differ at their first letter.

Let $P_n$ be six copies of $L^{n-2}RL$ with the last three letters deleted. Let $S$ be the following 152 letters with line breaks removed.

~~~text
RRRLLRLRLLLRRRRLLLRRRLRRLLRRLRRLLLLLLLLRRLRLLLRRRLLLLRRLRLRLLLLRRLRRLLLLLRLL
LLLLLRRLLLLRLLLRRLRRLRLLLRRLLLRRRRLRRRLRLRRLLLRLRLLRLRRLLLLLRRRLLRLLLLLRRRRL
~~~

Let $D$ be either added string. For every integer $k\ge 0$ the same $S$, $D$ and $k$ work in the primitive rules $P_n S D R^k$ for all four references. [Short.lean](data/family-24/period-972/Short.lean) proves the 28-letter construction, and [Four.lean](data/family-24/period-972/Four.lean) proves the 29-letter one. Each includes the equality with all 152 previously fixed letters.

| Reference | Length with 28 added choices | Order | Least period | Entrance | Free choices used |
|---:|---:|---:|---:|---:|---:|
| 12 | 249 + k | 265 | 892 | 22,230 | 64 |
| 13 | 255 + k | 11 | 972 | 115,283 | 152 |
| 14 | 261 + k | 115 | 1,052 | 46,650 | 100 |
| 15 | 267 + k | 489 | 1,132 | 217,575 | 180 |

The 29-letter version adds one letter to each word and changes only the last row’s traversal and entrance. The earlier rows never need any added choice. Measured read onsets apply to the literal words on the plates. Different cyclic lengths can give different colours along the same path.

## When can histories share a suffix?

[Splice.lean](data/family-24/period-972/Splice.lean) gives a test for any specified finite collection of successful approaches. A departure rank counts earlier departures from the current cell before reduction modulo rule length. Write $K=6n-3$ and let $W$ be one plus the largest rank used before the entrance. Record the letters at ranks $K$ through $W-1$, expanding the spelling cyclically if necessary.

1. A sufficiently long suffix preserves a recorded turn history exactly when it agrees with each recorded free letter. A previously fixed suffix can be checked for consistency in the same way.
2. A collection can share a suffix exactly when each pair agrees wherever their free letters overlap. Take the longest record. Every shorter one is its prefix. The four records need 64, 100, 152 and 180 or 181 letters.
3. Arbitrary further choices preserve each exact entrance, traversal and least period. For simultaneous primitivity one can finish with a common run of right turns at least as long as the longest word constructed so far. Any period at most half the new length would identify an R in that run with the initial L. The two explicit constructions above work even with zero padding.

This criterion tests whether given histories can coexist. Finding a successful history at another reference remains a separate problem.

## Exhaustion and competing highways

The [tree search](data/family-24/period-972/tree.cpp) starts from blank, follows determined moves and branches only at the first request for an unknown rank. It checks all protected counts and every empty continuation ray. An exact entrance prevents any new free read by the [cutoff theorem](data/family-24/period-892/Cutoff.lean). If the walker asks for another letter, it has not yet reached such an entrance.

The [256 subtrees](data/family-24/period-972/depth28.csv) partition the $2^{28}=268,435,456$ choices by their first eight letters. We resolved all 2,823 branches still pending at move 600,000. [Longer runs](data/family-24/period-972/longer.csv) reopened 40 prefixes at a 1,150,000-move deadline. [Independent replay](data/family-24/period-972/resolve.cpp) checks that each competing cycle closes with the same heading, has primitive heading period and resets unwrapped counts on every ray obtained by translating its visited cells forward. Induction gives the whole future. Later letters will never be read.

| Outcome through 28 new choices | Number of 28-letter completions |
|---|---:|
| Exact period-1,132 entrance | 1 |
| Settled into least period 788 | 11,547 |
| Asked for at least a 29th letter | 268,423,908 |

The [competing highways](data/family-24/period-972/locked.csv) have 2,783 distinct read prefixes. A prefix of length $j$ accounts for $2^{28-j}$ completions. One of the shortest adds `LRLLLLRRLRLLLRRLRRRL`. Its period-788 full-read onset is 186,315. Branches requesting more letters remain open to longer extensions, as order 476 illustrates.

The finite optimality result is computational. It counts new choices actually read before exact unwrapped entry. A shorter cyclic spelling might supply additional choices by wrapping. The result gives no universal lower bound on literal length or earliest path onset.

## All orders at reference thirteen

The two square-count triples are $(a,b,c)$ and $(8-a,9-b,11-c)$. Number the phases $j=120a+12b+c$. The smaller of $j$ and $1079-j$ identifies the order. The 1,080 phases form **540 cyclic orders**. Three had appeared in the earlier [transfer](data/family-24/period-892/extend.csv) and [chain](data/family-24/period-892/chain.csv) experiments. All 537 outstanding orders now have blank-start proofs. This brings complete coverage at references five through thirteen to **1,650 orders** on the [same drawing](FAMILY24.md).

[All972.lean](data/family-24/period-972/All972.lean) proves that for every order, either phase and every integer $M\ge336$, there exists a primitive length-$M$ rule attaining that traversal from blank. For every $k\ge0$ one can freely specify $k$ letters in a rule of length $339+k$, giving at least $2^k$ distinct realising rules of that length for each order.

[Order 499](https://lcww1.github.io/turmite-highway-atlas/period972.html#pick-499) uses 338 unwrapped letters. Lengths 336 and 337 both work because the cyclic wrap supplies the missing letters. The theorem `every499` explicitly covers those two lengths. The [length table](data/family-24/period-972/lengths.csv) tests every shorter primitive spelling preserving the recorded histories. No common length below 336 works for these histories. Different approaches could improve this bound.

The [primary rules](data/family-24/period-972/fixed13.csv) have 103 to 336 letters. Their first periodic paths begin at 12,358 to 190,627 moves. Proved entrances range from 13,079 to 191,344. The [two phases](data/family-24/period-972/gates.csv), [boundary trips](data/family-24/period-972/visits.csv) and [exterior counts](data/family-24/period-972/collar.csv) accompany each plate. Every primary approach has 145 trips. The interactive study compares four prescribed schedules. Only blank records supply observed clocks.

The search first sampled short words and longer continuations. It then varied letters close to successful approaches. Orders 29 and 389 provided central starting points. The final order illustrates the benefit of retaining a prefix. Changing rank 245 of the approach to [order 532](https://lcww1.github.io/turmite-highway-atlas/period972.html#pick-532) and choosing subsequent turns reached [order 523](https://lcww1.github.io/turmite-highway-atlas/period972.html#pick-523). The two proved frames have the same position (−17, 25) and heading north. The middle counts are five and three respectively.

[Order index](data/family-24/period-972/orders.csv) · [Witness sources](data/family-24/period-972/sources.csv) · [Discovery ledger](data/family-24/period-972/runs.csv) · [Plates and traces](https://lcww1.github.io/turmite-highway-atlas/period972.html#files972)

## Verification

The GPU screens help find candidates. Samples can overlap. Masked, out-of-range or unfinished trajectories imply no exclusion. The first 1,048,576 short inputs also ran on the CPU as a control. Sparse and dense simulations start again from blank to check each retained entrance, cell, heading and protected counts. Forward replay and backward stepping identify the earliest translated positions, poses and reads by checking the preceding mismatches. The plates start at full-read onset. Golly’s frozen bridge covers one to eight literal letters. These longer checks use independent native implementations.

[Kernel replay](data/family-24/period-972/kernel.txt) covers [546 modules](data/family-24/period-972/modules.txt). Lean proves entry, traversal, primitivity and least period. Earliest onsets and tree exhaustion are separate computations. [Universal reachability](OPEN_PROBLEMS.md#op-04--can-every-order-in-the-24-edge-family-start-from-blank) remains open. We make no claim of priority for individual spellings.

## Reproduction

Use Python 3.12 or newer with assertions enabled, C11 and C++17. Run these commands at the atlas root.

~~~sh
atlas="$PWD"
add="$atlas/data/family-24/period-972"
python3 -B tools/verify_period972.py --blank
python3 -B tools/evidence.py 972/389
python3 -B data/family-24/realisation/target.py 13 4 3 7 --length 336
~~~

In a fresh scratch checkout of [TurmiteLean at 56b2de76](https://github.com/lcww1/turmite-lean/tree/56b2de7639d43bfc49d7fc929bc225a9afd0a76f) with Lean 4.34.1, run `sh "$add/build.sh" 4`. It regenerates and compares certificate sources and runs kernel replay.

These optional commands repeat the expensive CPU census and the sampled discovery runs in new directories. The second needs Metal on macOS. Search timing is machine dependent.

~~~sh
python3 -B "$add/replicate972.py" tree tree-replay 6
python3 -B "$add/replicate972.py" samples sample-replay 6
~~~
