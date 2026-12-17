# All 36 period-492 orders from blank

**Update in v1.44.0** — [The period-572 study](PERIOD572.md) gives all 70 orders at eight, all period-412 orders at 53 letters and a general formula for the last approach.

[Compare every order](https://lcww1.github.io/turmite-highway-atlas/period492.html) · [Choose a rule length](https://lcww1.github.io/turmite-highway-atlas/realisation.html#target-7-1-1-2) · [Data and proofs](data/family-24/period-492/)

**Every admissible order at reference length seven occurs from blank.** There is a primitive 64-letter rule for each order and a primitive rule at every length from 134 onwards. At length 143 there are at least 256 distinct choices per order. These results concern the same [24-edge drawing](https://lcww1.github.io/turmite-highway-atlas/shapes/a4f247deee76e60d0f99.html). A new order here means a newly verified blank realisation relative to [v1.42.0](https://github.com/lcww1/turmite-highway-atlas/tree/v1.42.0/data/family-24). Seeded versions of all these orders were already known.

The reference length $n$ sets the two-block pattern and its least period $80n-68$. The carrier length $M$ counts letters of the primitive L/R rule run from the blank grid. Each order can have its own rule. The common length means the rules all have the same size.

| Reference $n$ | Least period | Orders | Lower bound on the shortest common length | Proved common length | Every length from |
|---:|---:|---:|---:|---:|---:|
| 5 | 332 | 4 | 29 | [43](data/family-24/period-492/Orders5.lean) | [174](data/family-24/realisation/AllFour.lean) |
| 6 | 412 | 15 | 37 | [54](data/family-24/period-492/Orders6.lean) | [108](data/family-24/period-412/AllFifteen.lean) |
| 7 | 492 | 36 | 45 | [64](data/family-24/period-492/Orders7.lean) | [134](data/family-24/period-492/Orders7.lean) |

The minimum common lengths and the first thresholds for all larger lengths remain open. In particular, we have yet to determine which lengths between 65 and 133 work for all 36 orders.

## How the three cells found the last pair

Write the first block as $(a,b,c)$, with $0≤a≤2$, $0≤b≤3$, $0≤c≤5$. Its partner is $(2-a,3-b,5-c)$. Exchanging blocks moves the phase and preserves the cyclic order. There are 72 splits and no fixed point under exchange. The [classification](data/family-24/Orders.lean) gives exactly 36 cyclic orders. Each block contains 29 right turns. Its length is $206+8(a+b+c)$, and the two blocks advance by $(2,2)$ in the east-facing frame.

Let $g(x,y)$ count **departures** before a candidate entrance. Take the head as the origin, forward as the positive horizontal axis and left as the positive vertical axis. The [three-cell theorem](data/family-24/period-412/Readout.lean) gives

$$
(a,b,c)=(22-g(-4,-3),\quad 23-g(-2,-5),\quad 5-g(3,-3)).
$$

We first require $g(0,0)=5$ and $g(-3,-4)=34$. The three cells identify the only possible split. Acceptance requires the full history on thirteen forward rays, including all required zeroes. Counts are unwrapped throughout. A match modulo the rule length alone could pass a different test.

The last pair was **$(1,1,2)$ and $(1,2,3)$**. The blocks take 238 and 254 moves. Its [64-letter rule](data/family-24/period-492/Small64x120240.lean) reaches $(30,19)$ facing east after **120,367** moves. The three counts are 21, 22 and 3.

```text
LLLLLRLLLLLLRLLLLLLRLLLLLLRLLLLLLRLLLLLRRRRLRRRLLRRLRRLLLRRLRRRR
```

[Plate](data/family-24/period-492/Small64x120240/plate.png) · [One period](data/family-24/period-492/Small64x120240/trace.csv) · [Onset window](data/family-24/period-492/Small64x120240/window.csv) · [Step through the two blocks](https://lcww1.github.io/turmite-highway-atlas/period492.html#pick-32)

The path begins repeating at 120,240. The pose and full read both repeat from 120,241. The later proof clock is a convenient phase for the entrance test. Across the study the three earliest onsets are computational measurements from reverse and forward replays. Lean verifies the blank approach to the stated proof clock, the infinite continuation and least period.

## Which rules were checked?

The [103 period-492 witnesses](data/family-24/period-492/roster7.csv) include 33 words at length 61, nine at 62 and 61 at 64. The [first complete set](data/family-24/period-492/first36.csv) used 32 at 61 and four at 64. The [common-length set](data/family-24/period-492/fixed7.csv) uses 64 throughout. The [36 prefix bounds](data/family-24/period-492/bounds.csv) use whichever source gave the best bound found for each order. Selection prioritised a small sufficient prefix for these bounds. The other sets preserve the discoveries even when a faster example subsequently appeared. The zero-based order number is the smaller of $j=24a+6b+c$ and $71-j$.

### Shorter common lengths

* [Four words at 43 letters](data/family-24/period-492/fixed5.csv) improve the earlier 46. Three already occur in the [older history table](data/family-24/realisation/prefixes.csv). The new [(0,1,2) witness](data/family-24/period-492/Small43x10797794.lean) has path onset 10,797,794 and proof clock 10,798,075. It escaped the first five-million-clock search.
* [Fifteen words at 54 letters](data/family-24/period-492/fixed6.csv) improve the earlier 55. Six of these words appear in the [period-412 records](data/family-24/period-412/witnesses.csv). At 53 letters the search found 14 orders. The outstanding pair at that length is $(0,2,1)$ and $(1,0,3)$. Both phases describe one order. A later entrance remains possible.

For each of the 36 original approaches, compiling the entire itinerary back to its shortest spelling returned the original length. A shorter rule for the same order could follow a different turn sequence.

### Why there is a lower bound

In the standard handedness the [multiplicity theorem](data/family-24/multiplicity/Multiplicity.lean) forces the first $K=6n-3$ cyclic letters. If $M≤K$ at most one word of that length is possible. Otherwise at most $2^{M-K}$ words remain. [UniqueOrder.unique](data/family-24/period-492/UniqueOrder.lean) proves that one blank word cannot support two distinct orders in this family, even with different entrance times and frames. Consequently $N>1$ orders require $M≥K+\lceil\log_2 N\rceil$. The counting argument in this paragraph is elementary. The two inputs are proved in Lean. The bound concerns aligned realisations of this family.

## Choosing free letters

The prefix construction uses an actual visit bound $B$ from the [balance proof](data/family-24/realisation/Balance.lean) for each source. Its hypotheses protect every requested letter of the approach and all forced letters of the highway. Every retained prefix here is primitive. The largest $B$ is 134. The [largest bound](data/family-24/period-492/Bound32.lean) and the other 35 proofs are linked in the [comparison table](https://lcww1.github.io/turmite-highway-atlas/period492.html#table492).

[AllTails.any_payload](data/family-24/period-492/AllTails.lean) gives each order at least $2^k$ primitive rules of length $135+k$, for every $k≥0$. The [general proof](data/family-24/period-492/Diversity.lean) uses an injective encoding. To reproduce the displayed words, take the first $B$ cyclic letters of the source followed by $B$ left turns. Read 134 cyclic letters of this auxiliary word, append any $k$ letters, then choose L as the last turn unless that would make the word a proper power. In that case R works by [completion](data/family-24/realisation/Completion.lean). The inserted letters survive unchanged. The proof uses the same entrance for every choice. The verifier checks all 9,216 words from the eight-letter example.

## A construction problem for arbitrary reference lengths

Start at the origin facing north. Propose a finite sequence of physical turns. At each move record the number of previous departures from the current cell. Call this number the rank. The turn requests a particular letter at that rank. The first $K$ letters are also requests, fixed by the reference family.

[Itinerary.lean](data/family-24/period-492/Itinerary.lean) proves three equivalences.

1. For any positive length $M$, an aligned blank realisation at that length exists exactly when a proposed approach ends in the required raw entrance and all requests at equal ranks modulo $M$ agree. This result permits powers. The [compiler](data/family-24/period-492/itinerary.py) additionally checks primitivity when a length is requested.
2. When length is free, agreement at identical ranks suffices. A word can then be made long enough to avoid wraparound. The converse uses [eventual attainment](data/family-24/realisation/Reachability.lean). An already aligned walk eventually reaches a phase with the required raw history.
3. For fixed $n$, a consistent approach for every split is equivalent to one common bound after which each split supports arbitrarily many free letters. The proof uses finiteness of the split set.

**What remains open** is how to construct a legal approach for an arbitrary split, uniformly in $n$. The equivalences turn that into a precise finite task for any proposed approach. They supply no general stopping time. Proving that the original $n$-letter reference word selects a given order is a separate question.

### How many choices can a deadline expose?

Let $F$ be the first free read, at 1,034 moves for five, 2,112 for six and $268n-231$ for $n≥7$. The [first-read theorem](data/family-24/realisation/FirstLetter.lean) establishes these clocks. A left/right walker cannot return to one cell within the next three moves. Thus at most one extra departure per cell can occur per four moves.

For a deadline $U$, [ClockBound.exact_width](data/family-24/period-492/ClockBound.lean) proves that a raw entrance by that deadline at a specified time and frame is possible at some length exactly when it is possible at the single length

$$
K+\left\lceil\frac{\max(0,U-F)}4\right\rceil.
$$

This width may include powers. One additional letter suffices for a primitive realisation. The bound is valid for words that wrap many times before entry.

[Two independent enumerations](data/family-24/period-492/early.csv) give the following computational exclusions across **all compatible rule lengths**. The deadlines are inclusive and apply to raw entrances. They impose no bound on the earliest repeating path.

| $n$ | Deadline | Maximum free ranks actually used | Terminal prefixes | Entrances |
|---:|---:|---:|---:|---:|
| 5 | 2,100 | 58 | 108,311 | 0 |
| 6 | 3,400 | 16 | 73 | 0 |
| 7 | 3,100 | 73 | 154,502 | 0 |

[Python](data/family-24/period-492/early.py) and [C++](data/family-24/period-492/branches.cpp) branch in opposite orders on the first request for each new rank. Every shorter cyclic rule follows one branch. Every terminal prefix admits all continuations. The programs agree on branch depths, earliest reads, move totals and counts. No state even passed the two fixed-cell checks together with the three split ranges. Python uses an unbounded dictionary. C++ aborts on a grid guard. The enumerations are reproducible computations, separate from the kernel proof of the width bound.

## Discovery and audit

The [screen](data/family-24/period-492/screen.csv) tested 46,137,344 distinct primitive words at reference length seven. The first 160,000 clocks at 61 letters yielded 28 orders. Extending that same search to 850,000 clocks raised the count to 32. At 62 letters we tested 90,000 clocks. At 64, an odd multiplier permuted all 25-bit suffixes. Those with at most ten R turns were tested for 260,000 clocks and the rest for 155,000. The two groups together covered all 36 orders. Each screen tests clocks from zero up to, but excluding, its stated limit.

The [proposals](data/family-24/period-492/proposals.csv) include 1,073 positive records for 1,007 distinct words across the three reference lengths. This includes repeat searches. The 816 distinct positive words at seven are discovery records. The individual proof archive for seven contains 103 of them. The [sparse replays](data/family-24/period-492/boundary.csv) independently checked all 77,205 dense-grid exits from blank through the corresponding deadlines. None produced an additional entrance. A finite search cannot rule out later entrances.

The initial dense search stopped one batch on a counter guard at reference length five. We widened the counters, retained completed batches by input digest and reran the incomplete work. The published scanner uses 32-bit counts and reduces a rank modulo the word length for the turn lookup when beyond the cached table. The history comparisons always use the full count.

The [kernel replay](data/family-24/period-492/kernel.txt) covers 166 proof modules. These comprise 122 direct witnesses, 36 prefix bounds, three complete order sets, a combined free-letter theorem and four general results. Lean reports dependencies only from `propext`, `Classical.choice` and `Quot.sound`. The native Golly bridge validates words of length at most eight, outside the range of these carriers. Independent checks here use C++, C, Python and Lean. The main rule and drawing censuses are unchanged.

## Reproduction

Use Python 3.10 or later with assertions enabled, a C11 compiler and a C++17 compiler. Set `atlas` to the absolute path of the atlas checkout. In an empty scratch directory the following checks the archive, replays the witnesses from blank, repeats both early searches and tests a supplied word against the itinerary compiler.

```sh
set -eu
base="$atlas/data/family-24"
lib="$base/realisation"
src="$base/period-492"
python3 -B "$atlas/tools/verify_period492.py" --blank
python3 -B "$lib/target.py" 7 1 1 2 --length 64
python3 -B "$lib/target.py" 5 0 1 2 --length 43
python3 -B "$lib/target.py" 6 0 2 1 --length 54
w=$(python3 -B "$lib/target.py" 7 1 1 2 --length 64 | tail -1)
python3 -B "$src/itinerary.py" 7 --rule "$w" --moves 120367 --save-path approach.txt
python3 -B "$src/itinerary.py" 7 --path approach.txt --payload LRRLLRLR
```

For the proofs, change to a clean scratch checkout of [TurmiteLean at 56b2de76](https://github.com/lcww1/turmite-lean/tree/56b2de7639d43bfc49d7fc929bc225a9afd0a76f) using Lean 4.34.1. Retain the shell variables above. Adjust the worker count for available memory.

```sh
cp "$base/Orders.lean" "$base/Geometry.lean" "$base/multiplicity/Multiplicity.lean" TurmiteLean/
for mod in CarrierMachine CarrierParts CarrierSound CarrierLift CarrierJoin FreeTurn FirstLetter Reachability Balance Completion
do
    cp "$lib/$mod.lean" TurmiteLean/
done
lake build TurmiteLean.CarrierJoin TurmiteLean.Completion TurmiteLean.FirstLetter
cp "$lib/parts.py" "$lib/small.py" "$lib/compact.py" .
cp "$src/proof492.py" "$src/combined.py" "$src/payload.py" "$src/recheck.py" .
cp "$src/UniqueOrder.lean" "$src/Diversity.lean" "$src/Itinerary.lean" "$src/ClockBound.lean" .
python3 -B proof492.py "$src" 4 roster5.csv roster6.csv roster7.csv bounds.csv
python3 -B combined.py "$src"
python3 -B payload.py "$src"
lp="$(lake env printenv LEAN_PATH):$PWD"
compiler="$(lake env which lean)"
for mod in UniqueOrder Diversity Itinerary ClockBound Orders5 Orders6 Orders7 AllTails
do
    LEAN_PATH="$lp" "$compiler" -s 262144 "$mod.lean" -o "$mod.olean" >"$mod.log" 2>&1
done
while read -r mod
do
    cmp "$mod.lean" "$src/$mod.lean"
done <"$src/modules.txt"
python3 -B recheck.py "$src/modules.txt" 4
```

To repeat the larger discovery searches separately, choose a fresh output path. The scripts compare input batch digests, counts, positive records and sparse replays against the published results.

```sh
python3 -B "$src/repeat.py" raw 8
python3 -B "$src/resolve_edges.py" raw 8
python3 -B "$atlas/tools/verify_period492.py" --raw raw
```
