# All 396 period-892 orders from blank

[Period 972](PERIOD972.md) completes reference thirteen and extends the shared suffix to reference fifteen.

[Explore the orders](https://lcww1.github.io/turmite-highway-atlas/period892.html) · [Build a rule](https://lcww1.github.io/turmite-highway-atlas/realisation.html#target-12-2-6-1) · [Download the three related rules](https://lcww1.github.io/turmite-highway-atlas/period892.html#shared) · [Reproduce the results](#reproduction)

**For every admissible order at reference twelve and every integer $M\ge216$, there is a primitive rule of length $M$ which reaches that highway from blank.** [The joint Lean proof](data/family-24/period-892/All892.lean) covers both starting phases. This brings complete coverage at references five through twelve to 1,110 cyclic orders.

A second result connects three references. Fix one string of 152 letters and append any number of right turns. Putting this same suffix after the respective forced prefixes gives primitive rules of least highway periods 892, 972 and 1,052. [Lean checks all three families](data/family-24/period-892/Shared.lean).

These results concern the [same 24-edge drawing](FAMILY24.md). The contributions here are blank-start witnesses, timing results and a construction across references. We make no claim of priority for individual long spellings.

## Which order is which?

The successive blocks have square counts $(a,b,c)$ and $(7-a,8-b,10-c)$, with $0\le a\le7$, $0\le b\le8$ and $0\le c\le10$. A phase has index $j=99a+11b+c$. Its order number is the smaller of $j$ and $791-j$. The 792 phases form 396 distinct cyclic orders. Every pair of blocks moves the walker by $(2,2)$ in the local frame. The witnesses retain their physical shift and starting heading.

[![Period 892, order 265](data/family-24/period-892/Order265/plate.png)](https://lcww1.github.io/turmite-highway-atlas/period892.html#pick-265)

[Order 265](data/family-24/period-892/Order265.lean) pairs $(2,6,1)$ with $(5,2,9)$. Its proof starts with the second of those phases. The earlier onset clocks answer different questions.

| Order | Letters | Path | Pose | Full read | Proved from |
|---|---:|---:|---:|---:|---:|
| [273](data/family-24/period-892/Order273/plate.png) | 96 | 12,404 | 12,405 | 12,405 | 12,595 |
| [265](data/family-24/period-892/Order265/plate.png) | 133 | 22,001 | 22,002 | 22,003 | 22,230 |
| [65](data/family-24/period-892/Order065/plate.png) | 100 | 28,627 | 28,628 | 29,096 | 29,315 |
| [65, second rule](data/family-24/period-892/Supply065/plate.png) | 100 | 50,445 | 50,446 | 50,446 | 50,708 |
| [236](data/family-24/period-892/Order236/plate.png) | 216 | 102,991 | 102,992 | 103,380 | 103,640 |

Path measures the earliest repetition of translated positions. Pose adds headings. Full read adds the colour read before each move. Independent forward and reverse computations check the preceding mismatches and the repeating windows. The plates start at full-read onset. Each Lean certificate proves a blank replay to the stated entrance, primitivity of the selected word, its ordered traversal and least period. Earliest onset is a computational result.

[Order index](data/family-24/period-892/orders.csv) · [Primary rules and clocks](data/family-24/period-892/fixed12.csv) · [Extra rule](data/family-24/period-892/extras.csv) · [Both entrances](data/family-24/period-892/gates.csv) · [Plates, traces and proofs](https://lcww1.github.io/turmite-highway-atlas/period892.html#files892)

## Which lengths work?

The recorded rules have 96 to 216 letters. A departure rank is the number of earlier departures from a cell, before reducing it modulo the rule length. The cyclic spelling fixes the turn at each rank. At reference twelve, ranks 0 through 68 are prescribed. The [prefix criterion](CENTRAL732.md#which-lengths-reproduce-a-given-approach) determines how many further letters the approach needs.

For each history the [length table](data/family-24/period-892/lengths.csv) tests every shorter primitive spelling by cyclic repetition. Order 236 sets the common bound. There is no smaller common length for these 396 histories. Whether different approaches could improve 216 is open. Counting gives $M\ge78$ within the construction. With only eight free bits after the forced 69 letters there would be at most 256 spellings. A shorter word entirely determined by the forced prefix cannot cover the orders either.

For each order, [the payload theorem](data/family-24/period-892/All892.lean) allows $k$ arbitrary letters in a primitive rule of length $217+k$. Thus there are at least $2^k$ distinct rules of that length for each order. [Try it](https://lcww1.github.io/turmite-highway-atlas/period892.html#carry892).

## How the search worked

Seventeen disjoint batches of 100-letter words used 31 shuffled bits after the forced prefix. Metal screened 142,606,336 inputs to a deadline of 90,000 moves. Every possible match, grid exit and counter overflow returned to the CPU. An overlapping CPU control on the first 2,097,152 inputs found exactly the same eleven positives. Later searches flipped a letter near the end of an approach and varied subsequent letters. Every trial began from blank.

| Stage in the [ledger](data/family-24/period-892/runs.csv) | Orders covered |
|---|---:|
| Seventeen initial batches | 194 |
| First two searches around successful words | 221 |
| Two further rounds of branching | 334 |
| Two searches focused on $c=5$ | 367 |
| Middle columns and shared pairs of counts | 392 |
| Last four orders, with a deadline of 140,000 | 396 |

The initial batches found only one of the 36 central orders, [368](data/family-24/period-892/Order368.lean). Variants of that rule supplied 17 more, and another round added 16. The final four gaps were 212, 234, 245 and 359. Selecting parent histories with matching $a,c$ and varying their later letters closed all four. A later search shortened several approaches. [Sources of the final witnesses](data/family-24/period-892/sources.csv)

The 180,765,184 trials exclude the overlapping control and the separate cross-reference experiment. The searches retained 2,615,048 positive records. Focused batches suppressed already covered orders with ordinary exterior counts and masked long-phase returns. Many words agree on every letter used. These are targeted results, unsuitable for estimating the frequency of highways.

The [exterior census](data/family-24/period-892/supply.csv) distinguished 907,235 records by phase, clock, pose and effective prefix at the short approach. One had 13 entries at F instead of 11. Its [second rule for order 65](data/family-24/period-892/Supply065.lean) makes 135 trips. All primary records have 133. All records had 11 entries at G and ten northbound arrivals at V. This sample leaves the general [supply question](OPEN_PROBLEMS.md#op-07--can-more-than-nine-arrivals-come-from-the-south) open.

## When letters become relevant

[Change the reference and the earlier turns](https://lcww1.github.io/turmite-highway-atlas/period892.html#clocks) · [All 31 clocks and poses](data/family-24/period-892/clocks.csv)

Write $K=6n-3$. The first free read consults rank $K$ at $268n-231$ completed moves for $n\ge7$. [The second](PERIOD812.md#when-a-new-letter-can-matter) depends on that choice. The third consults rank $K+2$.

| First choices | Third clock | Cell | Heading | Valid from |
|---|---:|---|---|---:|
| [LL](data/family-24/period-892/ReadLL.lean) | $540n-303$ | $(-1,-2)$ | west | 7 |
| [LR](data/family-24/period-892/ReadLR.lean) | $372n-275$ | $(-1,-2)$ | east | 7 |
| [RL](data/family-24/period-892/ReadRL.lean) | $568n-327$ | $(-1,-2)$ | east | 8 |
| [RR](data/family-24/period-892/ReadRR.lean) | $292n-232$ | $(-2,-2)$ | north | 8 |

At twelve these clocks are 6,177, 4,189, 6,489 and 3,272. On the RR branch the next new rank occurs at a different cell. All four branches for the third read, eight for the fourth and sixteen for the fifth have affine clock proofs valid together from nine. Their individual lower limits matter. For example at seven RR gives 1,816 rather than the 1,812 obtained by extrapolating its formula. The [checker](data/family-24/period-892/FreeRanks.lean) verifies each turn and repeated square circuit, including repeated use of earlier free ranks. Its [indexed implementation](data/family-24/period-892/Indexed.lean) is proved equivalent.

**An unbounded sequence of levels has one formula.** If $n\ge7$, $0\le q\le n-3$ and the first $q+2$ free letters are L, rank $K+2+q$ is first read at
$$540n-303+4q$$
at $(-1,-2)$ facing west. At the third read the four counts around the square are $6n-1,5n+1,5n-1,4n+1$. Each further left choice permits one more circuit in the stated range. [Square counts](data/family-24/period-892/Square.lean) · [All-left proof](data/family-24/period-892/LeftRun.lean)

**A necessary condition for entry.** From an exact unwrapped entrance onward the departure rank at the head is always below $K$. Every new free rank must therefore have appeared strictly earlier if it appears at all. The first five clocks imply that for every $n\ge9$ an unwrapped entrance has $T>292n-224$ and its approach uses at least $6n+2$ cyclic letters, counting wraps. At twelve this gives $T\ge3281$ and at least 74 letters read. This lower bound concerns the exact entrance used by the construction. It is not a lower bound on the earliest periodic path or on literal word length. [Cutoff and exact agreement for the entire future](data/family-24/period-892/Cutoff.lean)

## One suffix for three references

To construct the forced prefix $P_n$, repeat the block of $n-2$ left turns followed by R and L six times and delete the last three letters. Let $S$ be the following 152 letters, with line breaks removed.

~~~text
RRRLLRLRLLLRRRRLLLRRRLRRLLRRLRRLLLLLLLLRRLRLLLRRRLLLLRRLRLRLLLLRRLRRLLLLLRLL
LLLLLRRLLLLRLLLRRLRRLRLLLRRLLLRRRRLRRRLRLRRLLLRLRLLRLRRLLLLLRRRLLRLLLLLRRRRL
~~~

For every $k\ge0$, use the word $P_n S R^k$. The same $S$ and the same $k$ work in all three rows.

| Reference | Length | Order | Least period | Entrance | Shift | Free letters used |
|---:|---:|---:|---:|---:|---|---:|
| [12](data/family-24/period-892/Order265.lean) | $221+k$ | 265 | 892 | 22,230 | $(2,-2)$ | 64 |
| [13](data/family-24/period-892/Carry13x265.lean) | $227+k$ | 11 | 972 | 115,283 | $(2,2)$ | 152 |
| [14](data/family-24/period-892/Carry14x265.lean) | $233+k$ | 115 | 1,052 | 46,650 | $(2,-2)$ | 100 |

[Shared.lean](data/family-24/period-892/Shared.lean) proves primitivity and the highway statements for every $k$. The linked individual records use only the required prefixes. Adding unread letters preserves the entire turn history, while colour readings can change with rule length. The earlier onset clocks on a plate refer to its own literal word.

The order in which the suffix was found matters. Start with the 64 choices used by order 265. Retain those and add 36 for reference fourteen. Retain all 100 and add 52 for thirteen. A successful approach stays valid when more choices are fixed. The [interactive construction](https://lcww1.github.io/turmite-highway-atlas/period892.html#shared) downloads all three rules.

To test transfer, we took the exact post-prefix choices of each of the 396 primary histories and changed the forced part. At twelve all 396 checks reproduced the recorded clock and pose. At thirteen and fourteen all 396 ran out of specified letters before a matching entrance. At eleven, 387 exhausted the prefix and nine reached the 200,000-move stopping point. These tests say nothing negative about later continuations. [All 1,584 tests](data/family-24/period-892/transfer.csv)

Sampling 4,096 continuations for each prefix at thirteen and fourteen gave [seven new witnesses](data/family-24/period-892/extend.csv). Keeping those longer prefixes and sampling 24,576 continuations each for the other reference gave [the eighth](data/family-24/period-892/chain.csv). Their onset measurements and Lean files are available in the explorer. Together they cover three orders at thirteen and five at fourteen. They are outside the period-892 count.

There is no general guarantee that a partially fixed suffix can be extended to the next reference, or to an arbitrary prescribed order. The [universal reachability problem](OPEN_PROBLEMS.md#op-04--can-every-order-in-the-24-edge-family-start-from-blank) remains open.

## Reproduction

Use Python 3.12 or newer with assertions enabled and C11 and C++17 compilers. Set the shell variable `atlas` to this checkout’s absolute path. The full verifier independently replays the witnesses, checks the tables and regenerates the certificate sources. The Golly bridge’s validated range ends at eight literal letters. These longer words use independent native simulations and Lean.

~~~sh
set -eu
add="$atlas/data/family-24/period-892"
python3 -B "$atlas/tools/verify_period892.py" --blank
python3 -B "$atlas/tools/evidence.py" 892/265
python3 -B "$atlas/data/family-24/realisation/target.py" 12 2 6 1 --length 216
~~~

Use a fresh scratch checkout of [TurmiteLean at 56b2de76](https://github.com/lcww1/turmite-lean/tree/56b2de7639d43bfc49d7fc929bc225a9afd0a76f) with Lean 4.34.1. From its root run the [build script](data/family-24/period-892/build.sh). It copies prerequisites, generates the certificates, compares the source files and runs kernel replay. The argument sets the worker count.

~~~sh
sh "$add/build.sh" 4
~~~

[441 modules](data/family-24/period-892/modules.txt) · [Kernel replay log](data/family-24/period-892/kernel.txt) · [Per-rule generator](data/family-24/period-892/proof892.py)

The optional discovery runs use substantial scratch space and time. In a fresh scratch directory the first pair of commands reproduces the Metal and CPU ledger on macOS. The other three commands independently run the continuation experiments on a CPU. Positive certificates can be checked without repeating these searches.

~~~sh
python3 -B "$add/replicate892.py" campaign 8
python3 -B "$atlas/tools/verify_period892.py" --raw campaign/work
mkdir continuations
python3 -B "$add/extend.py" "$add" continuations "$add/../period-732" 6
python3 -B "$add/continue_prefix.py" continuations 6
~~~
