# LLRRL · Consecutive radius records

[Open problems](../../../OPEN_PROBLEMS.md) · [The column argument](columns.md) · [Source](fresh.cpp) · [Enumeration](fresh.csv)

For the blank walk, let τ(m) be the first visit to active-face radius m in the maximum norm. If m ≥ 1, r ≥ 1 and the last record exists, then

**τ(m+r) − τ(m) ≥ 102r − 301.**

Thus every 302 consecutive gaps include a gap of at least 102 physical moves. The lower bound applies to a block of records arbitrarily far into the walk. It does not prove that the individual gaps are unbounded, which would suffice for [OP-08](columns.md#a-weaker-target-than-logarithmic-growth).

Two other consequences are **τ(m) ≥ 102m for attained m ≥ 4** and **P ≥ 102‖v‖∞ for any translation period P and displacement v** from finite initial paint. The first bound excludes m = 3 because τ(3) = 263.

## The first 25 entries

The [field-atlas proof](https://github.com/lcww1/turmite-field-atlas/blob/75aff53b9795bb621ce105aba3042bdce81aaa0a/data/short-sweep/excursions/returns/README.md) gives 21 forced returns, a bound at every physical clock of 86 times the head norm minus 237 and a corresponding period factor of 86. The earlier [42m column argument](columns.md) is independent of that calculation. Its linear coefficient was already weaker than the field-atlas estimate at large radii.

The new calculation extends the same connected-component induction. Rotate a fresh half-plane to x ≥ 0 and translate the first entry height to even parity. Start each excursion facing east at (0,y), allow arbitrary even y, and stop at the first landing with x = −1. Retain all writes on the half-plane between excursions. Alternation of the step axes guarantees this entry parity in an actual walk.

**The first 25 excursions all return.** The upper bound hᵢ for the largest physical x reached in the first i excursions is 0 for i = 1,2, then 1 for 3–7, 2 for 8–16 and 3 for 17–25. Smaller connected histories are included by taking running maxima.

### Why the search suffices

A support includes every site departed from on the far side, including sites restored to blank. Link two excursions if their supports overlap. Disjoint components of a finite history can be executed separately, preserving the original order within each component. No step uses a read from another component.

Assume all smaller histories return and all connected ones have been tabulated up to even vertical translation, retaining support and colours. Translate the next entry to y = 0. On the first query of a site outside the currently exposed supports and earlier queries, either it was blank and unused or some prior component must be placed there. Branch over all affordable components and all parity-correct translations making them contain this site, rejecting overlaps with previous queries or placements. Charge each component its number of entries. Its colours agree with its final state at first contact, as the current path has read none of its support. A new unused site is recorded even when later restored to zero.

Every real history supplies a branch. Uncontacted components have no effect. With k−1 previous entries available, a branch that returns after spending all its budget represents a connected k-entry history. Its placed components can be executed before the final excursion. If budget remains, the connected part has lower cost and is covered at an earlier level. Conversely, every prior component of a connected k-entry history must touch the last excursion. These observations justify induction and merging exactly equal states at equal cost. All branches, including those with unspent budget, must return for a test to pass. An infinite excursion would be followed by a branch through any finite prefix and trigger a guard.

[The checker](fresh.cpp) encodes six x coordinates per row as base-six digits, with zero reserved for unused and 1–5 for colours 0–4. Disjoint rows merge by integer addition. The support is translated to start at the greatest even height at or below its lowest row. A hash table locates candidates and equality checks all 32 packed rows. The last nonempty row determines the occupied length. A space, time, storage or table guard failure invalidates a run. No state storage is needed for the last level. The first 21 levels reproduce the published trial and return counts and all three maxima, and all 20 earlier stored-state counts agree.

## Applying the count to a moving interval

Orient one axis toward the signed face coordinate that first reaches m+r at the end of the interval. Let k = 0 for east or north, 1 for west or south. By the [face convention](rings.md#the-two-rings), the signed physical projection differs from that signed face coordinate by either k−1 or k. Start **one move before τ(m)**. Until and including that instant the projection has always been at most b = m−1+k. At τ(m+r) it is at least b+r. Hence every cut with far side starting at b+j, j ≥ 1, is fresh at the start.

At the final landing, for each i and 1 ≤ j ≤ r−hᵢ−1, the depth beyond cut j exceeds hᵢ. Therefore the ith exit back across cut j has already occurred. All these backward steps are distinct. There are at least

    W = Σᵢ max(0,r−hᵢ−1) ≥ 25r − 75

such steps. With net gain at least r, the number of steps on that axis is at least r+2W. If the final projection equals b+r, the last move is transverse. Indeed, a new face record uses a right turn and a move toward the target along the chosen axis would give projection b+r+1. With a transverse last move, alternation gives at least 2(r+2W) total steps. If the final projection is larger, the extra unit of net gain pays for any parity loss. Subtracting the initial extra move proves the bound. The same proof works for records of a single signed face coordinate.

Taking m = 6 and using [τ(6) = 2,757](columns.csv) absorbs the constant for all larger radii. The same table gives τ(4) = 533 and τ(5) = 1,151. For a finite seed take b large enough to include all initial paint and the head in the chosen direction. At a later head position of projection b+r, the same cut count gives at least 102r−301 elapsed moves by alternation alone. Apply this to times A+nP on a translating tail in the direction of a largest displacement component and divide by n. The result follows as n grows.

## Reproduction

Run from a writable copy. This is a finite computer-assisted proof outside Lean. Expect several GiB of memory.

```sh
c++ -std=c++17 -O3 -Wall -Wextra fresh.cpp -o fresh
./fresh 25 > actual.csv && diff -u fresh.csv actual.csv
python3 -B fresh.py
```
