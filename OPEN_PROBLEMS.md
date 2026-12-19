# Open problems

[Interactive register](https://lcww1.github.io/turmite-highway-atlas/open-problems.html) · [Short-rule CSV](data/open-problems/short-rules.csv) · [Onset calculator](https://lcww1.github.io/turmite-highway-atlas/open-problems.html#short-bounds) · [Questions and references](data/open-problems/problems.json) · [Data and update policy](data/open-problems/)

The 157 spellings in the original register represent 153 primitive roots. The current ledger leaves 152 spellings open, representing 148 primitive roots.

These questions are open in the cited research at the dates shown. A finite observation describes a particular run.

## OP-01 · Which short rules eventually translate?

**Open** · Reviewed 2026-12-19 · [Permalink](https://lcww1.github.io/turmite-highway-atlas/open-problems.html#OP-01)

Start each L-first word of one to eight letters on a blank grid, with the head at the origin facing north. A highway repeats the head path from some move onwards, with a positive period and a fixed nonzero displacement.

Five of the original 157 starts now have exclusions. Lean proves the expansions of LLLLLRLL, LLLLRLLL, LRRRLLLR and LLRRLRLL from blank. For LRLRRR, independent blank replays supply the entrance to a Lean continuation proof. The 152 remaining spellings represent 148 primitive words. The four shortest roots and their doubles have new onset bounds. For these eight and the five phases of LLLRR, Lean proves that onset plus period must exceed 65,536. The larger bounds use external computations. For these 13 spellings, exhaustive searches also force infinitely many nonzero first returns after leaving a 7 × 7 square. Every possible highway has a period at least 58 times its largest absolute displacement component. Unit diagonal drift is impossible for LRL, LRLL and their powers. Combining this with the frontier bounds forces periods of at least 132 and 116 respectively.

For each start, supply a verified entrance and propagation argument from blank, or prove that every nonzero translating tail is impossible. A longer finite run can improve a record without settling it.

[Browse the short rules](https://lcww1.github.io/turmite-highway-atlas/open-problems.html#short-rules) · [Test a proposed period](https://lcww1.github.io/turmite-highway-atlas/open-problems.html#short-bounds) · [Diagonal drift proof](https://github.com/lcww1/turmite-field-atlas/tree/75aff53b9795bb621ce105aba3042bdce81aaa0a/data/short-sweep/induction/diagonal/UNIT.md) · [First returns and unbounded ages](https://lcww1.github.io/turmite-highway-atlas/open-problems.html#OP-08) · [Power transfer and finite bounds](https://github.com/lcww1/turmite-lean/tree/2f9e597075ba7234190c3e9b0aa0c8505f4b1632/studies/short-powers) · [Replay records](https://github.com/lcww1/turmite-field-atlas/tree/09baea6f83c2f6d53227904054b888265262aeba/data/short-sweep/short-powers) · [Five exclusions and proof scopes](coverage-notes.html#short-exclusions) · [Evidence and detector limits](coverage-notes.html#search-horizons) · [How to prove propagation](https://github.com/lcww1/turmite-highway-atlas/blob/f6f88dbe952448f16ad1278c4b4217b058c2c003/METHODS.md#checking-an-infinite-tail-from-finite-data)

## OP-02 · Is 65 the first exceptional length?

**Open** · Reviewed 2026-12-19 · [Permalink](https://lcww1.github.io/turmite-highway-atlas/open-problems.html#OP-02)

Take n − 2 left turns, then R and L, for n ≥ 7. From blank, is the least eventual translation period 56n − 52 at every length below 65?

At 65 the proved period is 80n − 68. The latest combined Lean reduction in this register leaves 26 lengths below 65 to discharge and 566 in the wider classification. Numerical matches already exist for the small cases.

Complete the blank-start proofs and least-period arguments for those 26 lengths, or give a verified smaller exception. An entrance proved only for a prepared field leaves the blank approach open.

[26 remaining lengths](data/single-right/exceptions/pending-low.csv) · [Proof status](sweep-decisions.html#single) · [Formal reduction](https://github.com/lcww1/turmite-lean/tree/b540e60e23b4f4d7cb036508c5cb5b643829d8e8/studies/short-sweep/decisions/single)

## OP-03 · How short can the period-812 rules be?

**Open** · Reviewed 2026-12-19 · [Permalink](https://lcww1.github.io/turmite-highway-atlas/open-problems.html#OP-03)

Find the smallest common length M such that every one of the 280 orders in the reference-eleven family can be reached from blank by a primitive M-letter rule. Each order may use a different rule.

Counting gives M ≥ 72 for this construction. The selected approaches work at 192 and all greater lengths. The minimum of 192 applies to those particular approaches.

Give witnesses for every order at one common length and exclude at least one order at each smaller candidate length. Alternative entrances must be considered. Orders 186 and 216 set the current bound.

[Compare the orders](period812.html) · [Length table](data/family-24/period-812/lengths.csv) · [Bounds and hypotheses](https://github.com/lcww1/turmite-highway-atlas/blob/f6f88dbe952448f16ad1278c4b4217b058c2c003/PERIOD812.md#which-lengths-work)

## OP-04 · Can every order in the 24-edge family start from blank?

**Open** · Reviewed 2026-12-19 · [Permalink](https://lcww1.github.io/turmite-highway-atlas/open-problems.html#OP-04)

For every reference length n ≥ 5, does each admissible cyclic order of the 29-right construction arise from some finite primitive word on a blank grid? The witness length may differ from n.

All 2,365 orders at references five through fourteen have blank witnesses. At reference fourteen every order occurs at every length from 335. Both shared suffixes extend through reference sixteen. Lean proves that certain prefixes force a competing highway for every continuation. The question for arbitrary n and split remains open.

Construct a compatible approach for arbitrary n and split, or rule out every possible blank approach to a particular admissible order. Missing a deadline only excludes that search window.

[Period 1,052 and five references](period1052.html#shared) · [Period 972 and one suffix at four references](period972.html#shared) · [Period 892 and a shared suffix](period892.html#shared) · [Reachability criterion](realisation.html) · [Family construction](family24.html) · [Finite search theorem](https://github.com/lcww1/turmite-highway-atlas/blob/f6f88dbe952448f16ad1278c4b4217b058c2c003/PERIOD812.md#a-constructive-search-for-any-reference) · [Prepared and blank entrances](sweep-mechanisms.html#entrance)

## OP-05 · Does LLRR reach new sites in polynomial time?

**Open** · Reviewed 2026-12-19 · [Permalink](https://lcww1.github.io/turmite-highway-atlas/open-problems.html#OP-05)

Let T(m) be the first move by which the blank LLRR walk has visited m distinct sites, counting the starting site. Do constants C and q exist with T(m) ≤ C m^q for all m ≥ 1?

Arbitrarily late returns exclude a highway. An exponential upper bound is proved. All 17 measured doubling intervals through 16,777,215 completed gaps meet two sufficient conditions for a quadratic clock. Their universal validity is open.

Prove a polynomial upper bound for every m, or show that every fixed polynomial bound fails. A failure of one quadratic estimate would leave larger powers open.

[LLRR coverage](coverage.html#LLRR) · [Discovery gaps](sweep-decisions.html#discovery) · [Growth proofs](https://github.com/lcww1/turmite-lean/blob/e9352f3a74b5a93beb9fddc16df1a159bd3a9af3/RESULTS.md#growth-of-the-visited-region) · [Full doubling test](sweep-mechanisms.html#discovery)

## OP-06 · What happens to the two remaining 21-letter starts?

**Open** · Reviewed 2026-12-19 · [Permalink](https://lcww1.github.io/turmite-highway-atlas/open-problems.html#OP-06)

Classify the blank walks of LLRLRRLLLRLLLLLLLLLRL and LLRLRRLLLRLLLLRRLLLRR. These two words lie outside the short-rule ledger.

Of 304 selected starts, 265 have highway certificates and 37 have verified expanding schedules. Between seven and eight billion moves, all 7,510 issued passage times matched. The other 3,109 passages matched their final 1,024 predicted reads. Predicting those reads does not give the full duration.

For each literal word, prove a translating tail or rule one out. A useful intermediate target is a rule for the missing journey on each circuit, checked on new data.

[Timing observations](data/sweep/decisions/timings.csv) · [Edge forecasts](https://github.com/lcww1/turmite-field-atlas/tree/aba673f8d781bb1646cca7c53b756be6e2bac657/data/short-sweep/decisions/edges) · [Follow-up classifications](https://github.com/lcww1/turmite-field-atlas/tree/aba673f8d781bb1646cca7c53b756be6e2bac657/data/short-sweep/decisions/guards) · [Eight-billion-step test](sweep-mechanisms.html#edges)

## OP-07 · Can more than nine arrivals come from the south?

**Open** · Reviewed 2026-12-19 · [Permalink](https://lcww1.github.io/turmite-highway-atlas/open-problems.html#OP-07)

At reference eleven, use the short phase and the hypotheses of the northbound supply theorem. Count north-facing arrivals at V = (1, −4) up to the prescribed stop at H. Can a compatible blank approach give 12 or 14?

The theorem permits 9, 12 or 14. All 1,179,071 distinct approach records in the reported search gave nine. Many visits just below V need not change this count. A later local test accepts all 282 selected reference-eleven histories. New high-G constructions still use 36 painted sites farther away.

Give a blank witness satisfying the hypotheses and the larger count, or eliminate both larger counts for all such approaches. Preserve the frame, phase and stop condition.

[Supply diagram](period812.html#supply) · [Exact hypotheses](https://github.com/lcww1/turmite-highway-atlas/blob/f6f88dbe952448f16ad1278c4b4217b058c2c003/PERIOD812.md#northbound-supply) · [Lean alternatives](https://github.com/lcww1/turmite-highway-atlas/blob/f6f88dbe952448f16ad1278c4b4217b058c2c003/data/family-24/period-812/NorthSupply.lean) · [Local inlet obstruction](sweep-mechanisms.html#entrance)

## OP-08 · How far can the ant travel before its next visit to a cell?

**Open** · Reviewed 2026-12-19 · [Permalink](https://lcww1.github.io/turmite-highway-atlas/open-problems.html#OP-08)

Start from blank with LRL, LRR, LRLL, LRRR, their four doubles, or LLLRR, LLRRL, LLRRR, LRRLL and LRRRL. Age counts moves since the previous departure from the same cell. Radius is the largest absolute coordinate change during the trip. The site can vary from trip to trip.

Lean proves that unbounded nonzero read ages are equivalent to arbitrarily wide returns. Four expanding walks satisfy both conditions. For LRL, Lean also proves arbitrarily late first returns of radius at least four at distinct cells. Two external searches and a diameter argument force radius at least five in every 280 moves and at least six in every 105,850 moves from blank. LRLLRL inherits these bounds. Neither threshold proves unboundedness. The other seven roots have a radius-four guarantee. All 13 open starts retain the earlier age bounds. An independent radius-four search found eight cycles in 17,433,922,005 states. Its sole drifting candidate reads the wrong colour at move 64.

The next LRL step is to rule out a path whose late nonzero reads never exceed radius six. Such a path would need to attain six in every sufficiently late window of 105,850 moves. To prove unbounded ages by induction, exclude every larger exact radius cap as well. The last-entry test concerns all finite seeds. A failure on different paint does not settle the blank start.

[Explore the trips](https://lcww1.github.io/turmite-field-atlas/studies/short-sweep/returns/) · [Lean induction and checked base](https://github.com/lcww1/turmite-lean/tree/65f63b42cd2a2a8880ad1e19f5f827fa7ec637d3/studies/radius-induction) · [LRL time bounds](https://github.com/lcww1/turmite-field-atlas/tree/75aff53b9795bb621ce105aba3042bdce81aaa0a/data/short-sweep/induction/ages/QUIET.md) · [Exact quiet windows](https://github.com/lcww1/turmite-field-atlas/tree/75aff53b9795bb621ce105aba3042bdce81aaa0a/data/short-sweep/induction/graph/QUIET.md) · [Eight cycles and the failed drift](https://github.com/lcww1/turmite-field-atlas/tree/00f3ed17524d7986d0516b895b0257875d02e587/data/short-sweep/induction/graph) · [Lean equivalences and four applications](https://github.com/lcww1/turmite-lean/tree/ab58e739d766bbda5ca7f40041e936fc698af038/studies/return-excursions) · [Exhaustive checks and their limits](https://github.com/lcww1/turmite-field-atlas/tree/75aff53b9795bb621ce105aba3042bdce81aaa0a/data/short-sweep/excursions) · [All-time bounds CSV](data/sweep/excursions.csv) · [Measured trips and checkpoint assumptions](https://github.com/lcww1/turmite-field-atlas/tree/75aff53b9795bb621ce105aba3042bdce81aaa0a/data/short-sweep/excursions/trips) · [Select a literal rule](https://lcww1.github.io/turmite-highway-atlas/open-problems.html#short-bounds)

## Short rules

Select a word to inspect the live coverage record. The four exact repetitions retain their own initial phases and literal lengths. The [CSV](data/open-problems/short-rules.csv) gives the primitive roots and observed clocks.

### 3 letters · 2 original words

[LRL](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LRL) · [LRR](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LRR)

### 4 letters · 2 original words

[LRLL](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LRLL) · [LRRR](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LRRR)

### 5 letters · 10 original words

[LLLRR](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLLRR) · [LLRLR](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLRLR) · [LLRRL](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLRRL) · [LLRRR](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLRRR) · [LRLLL](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LRLLL) · [LRLLR](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LRLLR) · [LRLRR](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LRLRR) · [LRRLL](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LRRLL) · [LRRRL](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LRRRL) · [LRRRR](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LRRRR)

### 6 letters · 16 original words

[LLLRLL](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLLRLL) · [LLLRLR](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLLRLR) · [LLRLLL](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLRLLL) · [LLRLRR](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLRLRR) · [LLRRLR](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLRRLR) · [LRLLLL](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LRLLLL) · [LRLLRL](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LRLLRL) · [LRLLRR](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LRLLRR) · [LRLRLL](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LRLRLL) · [LRLRRL](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LRLRRL) · [LRLRRR](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LRLRRR) (excluded) · [LRRLLR](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LRRLLR) · [LRRLRL](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LRRLRL) · [LRRLRR](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LRRLRR) · [LRRRLL](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LRRRLL) · [LRRRRR](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LRRRRR)

### 7 letters · 45 original words

[LLLLLRR](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLLLLRR) · [LLLLRLL](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLLLRLL) · [LLLLRLR](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLLLRLR) · [LLLLRRL](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLLLRRL) · [LLLRLLL](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLLRLLL) · [LLLRLLR](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLLRLLR) · [LLLRLRL](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLLRLRL) · [LLLRLRR](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLLRLRR) · [LLLRRLL](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLLRRLL) · [LLLRRLR](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLLRRLR) · [LLLRRRR](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLLRRRR) · [LLRLLLR](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLRLLLR) · [LLRLRRR](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLRLRRR) · [LLRRLLL](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLRRLLL) · [LLRRLRR](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLRRLRR) · [LLRRRRL](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLRRRRL) · [LLRRRRR](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLRRRRR) · [LRLLLLL](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LRLLLLL) · [LRLLLRL](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LRLLLRL) · [LRLLRLR](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LRLLRLR) · [LRLLRRR](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LRLLRRR) · [LRLRLLL](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LRLRLLL) · [LRLRLLR](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LRLRLLR) · [LRLRLRL](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LRLRLRL) · [LRLRLRR](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LRLRLRR) · [LRLRRLL](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LRLRRLL) · [LRLRRLR](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LRLRRLR) · [LRLRRRL](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LRLRRRL) · [LRLRRRR](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LRLRRRR) · [LRRLLLL](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LRRLLLL) · [LRRLLLR](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LRRLLLR) · [LRRLLRL](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LRRLLRL) · [LRRLLRR](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LRRLLRR) · [LRRLRLL](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LRRLRLL) · [LRRLRLR](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LRRLRLR) · [LRRLRRL](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LRRLRRL) · [LRRLRRR](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LRRLRRR) · [LRRRLLL](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LRRRLLL) · [LRRRLLR](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LRRRLLR) · [LRRRLRL](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LRRRLRL) · [LRRRLRR](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LRRRLRR) · [LRRRRLL](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LRRRRLL) · [LRRRRLR](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LRRRRLR) · [LRRRRRL](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LRRRRRL) · [LRRRRRR](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LRRRRRR)

### 8 letters · 82 original words

[LLLLLRLL](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLLLLRLL) (excluded) · [LLLLLRLR](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLLLLRLR) · [LLLLRLLL](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLLLRLLL) (excluded) · [LLLLRLLR](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLLLRLLR) · [LLLLRLRL](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLLLRLRL) · [LLLRLLLL](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLLRLLLL) · [LLLRLLRL](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLLRLLRL) · [LLLRLLRR](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLLRLLRR) · [LLLRLRLL](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLLRLRLL) · [LLLRLRLR](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLLRLRLR) · [LLLRLRRL](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLLRLRRL) · [LLLRLRRR](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLLRLRRR) · [LLLRRLRR](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLLRRLRR) · [LLLRRRLL](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLLRRRLL) · [LLLRRRLR](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLLRRRLR) · [LLLRRRRR](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLLRRRRR) · [LLRLLLLL](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLRLLLLL) · [LLRLLLLR](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLRLLLLR) · [LLRLRLLL](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLRLRLLL) · [LLRLRLLR](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLRLRLLR) · [LLRLRLRL](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLRLRLRL) · [LLRLRLRR](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLRLRLRR) · [LLRLRRRL](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLRLRRRL) · [LLRLRRRR](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLRLRRRR) · [LLRRLLLR](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLRRLLLR) · [LLRRLLRL](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLRRLLRL) · [LLRRLRLL](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLRRLRLL) (excluded) · [LLRRLRLR](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLRRLRLR) · [LLRRLRRL](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLRRLRRL) · [LLRRLRRR](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLRRLRRR) · [LLRRRLLR](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLRRRLLR) · [LLRRRRLR](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLRRRRLR) · [LLRRRRRL](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLRRRRRL) · [LRLLLLLL](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LRLLLLLL) · [LRLLLLRL](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LRLLLLRL) · [LRLLLRLL](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LRLLLRLL) · [LRLLLRLR](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LRLLLRLR) · [LRLLRLLL](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LRLLRLLL) · [LRLLRLLR](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LRLLRLLR) · [LRLLRLRL](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LRLLRLRL) · [LRLLRLRR](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LRLLRLRR) · [LRLLRRLL](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LRLLRRLL) · [LRLLRRLR](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LRLLRRLR) · [LRLLRRRL](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LRLLRRRL) · [LRLLRRRR](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LRLLRRRR) · [LRLRLLLL](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LRLRLLLL) · [LRLRLLLR](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LRLRLLLR) · [LRLRLLRL](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LRLRLLRL) · [LRLRLLRR](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LRLRLLRR) · [LRLRLRRL](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LRLRLRRL) · [LRLRLRRR](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LRLRLRRR) · [LRLRRLLL](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LRLRRLLL) · [LRLRRLLR](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LRLRRLLR) · [LRLRRLRL](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LRLRRLRL) · [LRLRRRLL](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LRLRRRLL) · [LRLRRRLR](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LRLRRRLR) · [LRLRRRRL](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LRLRRRRL) · [LRLRRRRR](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LRLRRRRR) · [LRRLLLLR](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LRRLLLLR) · [LRRLLLRL](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LRRLLLRL) · [LRRLLLRR](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LRRLLLRR) · [LRRLLRLL](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LRRLLRLL) · [LRRLLRLR](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LRRLLRLR) · [LRRLLRRR](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LRRLLRRR) · [LRRLRLLL](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LRRLRLLL) · [LRRLRLRL](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LRRLRLRL) · [LRRLRLRR](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LRRLRLRR) · [LRRLRRLL](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LRRLRRLL) · [LRRLRRLR](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LRRLRRLR) · [LRRLRRRR](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LRRLRRRR) · [LRRRLLLL](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LRRRLLLL) · [LRRRLLLR](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LRRRLLLR) (excluded) · [LRRRLLRL](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LRRRLLRL) · [LRRRLLRR](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LRRRLLRR) · [LRRRLRLL](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LRRRLRLL) · [LRRRLRLR](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LRRRLRLR) · [LRRRLRRR](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LRRRLRRR) · [LRRRRLRL](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LRRRRLRL) · [LRRRRLRR](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LRRRRLRR) · [LRRRRRLL](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LRRRRRLL) · [LRRRRRLR](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LRRRRRLR) · [LRRRRRRR](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LRRRRRRR)

[How to record progress](https://lcww1.github.io/turmite-highway-atlas/open-problems.html#evidence)
