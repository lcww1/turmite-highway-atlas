# LLRRL · A twenty-sixth return and the equality case

[Open problems](../../../OPEN_PROBLEMS.md) · [First 25 returns](fresh.md) · [Ordered crossings](ordered.md) · [Search](reach.cpp) · [Results](reach.csv) · [Checks](reach.py)

**The first 26 entries across a fresh cut all return.** A hypothetical LLRRL highway from finite initial paint with period P and largest absolute drift component D must satisfy **P ≥ 106D**. For the blank walk the least possible period is at least **110**. This leaves all-time classification open.

## Streaming the final two levels

Use the [connected-component argument](fresh.md#why-the-search-suffices). At a fresh cut x = 0 supply arbitrary even entry heights facing east, retain all writes at x ≥ 0 and stop each excursion on its first landing at x = −1. Discarding disjoint histories is justified by the actual support of departures, including sites restored to colour zero.

[The search](reach.cpp) saves distinct connected states through 24 entries. Identical support and colours at a given cost give the same possible continuations. The packed array has a length word followed by one base-six word per row, with six columns and zero digits reserved for untouched sites. It keeps the same even shift as before. Hash collisions are resolved by comparing all rows. Bounds, capacity or stack guard failures invalidate a run.

At level 26 split the calculation according to the prior components touched.

* If all have size at most 24, the usual search suffices. Any untouched component is irrelevant.
* A previous component of size 25 uses all 25 earlier entries. The enumeration at level 25 passes each completed connected history directly to the final excursion checker. With every write still present it tries all even y such that (0,y) or (0,y+1) belongs to that support. These are all possible contacts. Otherwise the two fresh left turns send the head west at once. Undo the new excursion before trying another height. No set of level-25 states need be stored. These checks are on the final **extension** line, and repeated states can contribute more than once.

These two cases cover even a purported nonreturn. Each of its finite prefixes either sees only components available to the ordinary search or has made contact with a size-25 component. An infinite path in either case would trigger a guard. All branches returned. The ordinary search reaches a maximum duration of 82 moves at level 26. Extending the 25-entry histories adds 1,746,914,867 trials and raises the maximum to 90 moves. The greatest depth remains three. The maxima through level 25 agree with [the earlier search](fresh.csv). As a control, applying the split at level 20 reproduces the [known maxima](reach20.csv) even though the ordinary search there misses the longest excursion.

## Record gaps and speed

The largest x reached in the first i excursions is bounded by 0 for i ≤ 2, 1 through i = 7, 2 through i = 16 and 3 through i = 26. Write hᵢ for those bounds. Applying the [moving-interval argument](fresh.md#applying-the-count-to-a-moving-interval), there are at least

    Σᵢ max(0,r−hᵢ−1) ≥ 26r − 79

distinct backward steps on the chosen axis. For active-face records from blank, either of the radius or of one signed coordinate, this gives

    τ(m+r) − τ(m) ≥ 106r − 317

for m,r ≥ 1 when the records exist. Thus every 318 consecutive gaps contain one of at least 106 moves. The [early radius records](columns.csv) give τ(m) ≥ 106m from m = 4 onwards, using τ(6) = 2,757 to absorb the constant.

## If every cut attains the minimum

Orient an axis so its translation component is D > 0. Each sufficiently far cut has at least 27 east crossings. In a run of D consecutive far cuts the total number of horizontal crossings, including west crossings, is exactly P/2. Indeed each horizontal step in one period has one translate crossing a cut in that run. Thus P ≥ 2·53D. Equality forces 27 entries at every far cut.

In the equality case, at each sufficiently late time the chosen coordinate is **at most four behind its running maximum**. For a record X, consider cut X−4. Its first 26 entries cannot reach X. Therefore on first reaching X the walk has already entered for the last time and can never go below X−4.

Now suppose the drift is diagonal and rotate it to (D,D). Equality gives the four-unit bound on both axes. The difference of their running maxima must have span at least two on every sufficiently late tail from blank. Otherwise y−x would have span at most 1+4+4 = 9, contradicting the [ten-unit diagonal span obstruction](https://github.com/lcww1/turmite-field-atlas/tree/75aff53b9795bb621ce105aba3042bdce81aaa0a/data/short-sweep/excursions/diagonal) in the [register](../README.md).

For D = 1, both components must be odd by axis alternation. In every sufficiently late period each maximum increases exactly once, at a fixed phase, because the preceding full period dominates all earlier positions in that coordinate. Their difference therefore takes at most two consecutive values. Equality is impossible, and P is 2 modulo 4. Consequently P ≥ 110. Larger D already requires P ≥ 212. For D = 2 with diagonal drift, equality requires two consecutive records on one axis before a record on the other, in the cyclic order of new maxima.

## Reproduction

Use C++17 and allow about 1.5 GiB of memory for the larger search. These are finite calculations outside Lean.

```sh
set -e
c++ -std=c++17 -O3 -Wall -Wextra reach.cpp -o reach
./reach 20 > small.csv
diff -u reach20.csv small.csv
./reach 26 > full.csv
diff -u reach.csv full.csv
python3 -B reach.py
```
