# LLRRL · Exact ordered crossings and a span obstruction

[Open problems](../../../OPEN_PROBLEMS.md) · [Two-cut counterexamples](waves.md) · [25 forced returns](fresh.md) · [Graph code](ordered.py) · [Span checker](spans.cpp)

**For each fixed K it is decidable whether some finite seed admits an eastward highway with at most K east crossings on every sufficiently far vertical cut.** Keeping the *exact* height differences makes the graph criterion both necessary and sufficient. We also obtain restrictions without any cap on crossing counts. Every four consecutive fresh cuts crossed on the way sufficiently far east include a cut whose crossing heights span at least six units. The proof works with the distinct heights on each cut separately, regardless of how far apart the cuts' height intervals lie.

K is an input to the decision procedure. This leaves the unbounded-K question open. A finite seed that produces a highway would not settle the blank-start question.

## The graph

Cut j separates columns j−1 and j. Here eastward means strictly positive horizontal displacement, with arbitrary vertical displacement. Count height span as maximum minus minimum, over east and west crossings together. Consider the chronological height list of an entire far cut on an eastward highway. East and west alternate from east to east. Subtract the first height from the list. Its entries with indices 0,2,… are even, and those with indices 1,3,… are odd by the alternating arrival axes.

For integers K ≥ 1 and W ≥ 0 let G(K,W) have these normalised odd lists, of length at most 2K−1 and span at most W. Include an arrow A → B with an odd displacement d when the column between A and B+d accepts the following test.

1. Start with a blank column. Consume the first east arrival from A.
2. Read the arrival site, take a vertical step, read its new neighbour, and take a horizontal step. The outgoing height and direction must agree with the next crossing on the side just reached. Consume it.
3. If that list still has a crossing, consume its next arrival and repeat step 2, keeping the writes. Otherwise require the final departure to the right and both lists exhausted.

There is no missing move in this description of a column. Until the next visit the walk must stay on the side just reached. The first right departure follows an arrival two physical moves earlier, hence d differs by one from a height on A. This bounds the offsets to test.

[ordered.py](ordered.py) enumerates arrows by appending every permitted arrival, forcing its departure, then optionally stopping after a right departure. It verifies each resulting arrow directly. The [small examples](ordered.csv) count only vertices incident to arrows. For K = 6, W = 6 the graph has 9,066 such vertices and 132,125 arrows, but no path of two arrows. Small caps illustrate the construction. They are already covered by the stronger [25-entry bound](fresh.md). As a positive control the checker also verifies a two-arrow cycle for LR at offset −1 per arrow.

## Why a cycle suffices

Retain exact differences here. Collapsing gaps independently on every pair of cuts as in the earlier [relaxation](waves.md) need not preserve a common set of heights along a path.

On a finite graph path place successive lists using the arrow displacements. Shared lists now agree in all heights and in chronological order. On the half-plane x ≥ 0, start at the first east landing of the first list. Whenever the walk exits to x = −1, supply the next east landing in that first list. Stop on first reaching the rightmost cut.

The physical evolution follows a prefix of each column test. Indeed both copies of an interior cut have consumed the same number of crossings. If the ant departs across it, the neighbouring column's next event is that arrival. Before its first visit the neighbour can only be reached from the left. After a previous departure the walk has stayed on that side of the neighbour. Thus the next arrival agrees in side as well as in height. The leftmost list always allows reinjection after a west exit because it ends east. Each step pair consumes a crossing, so a finite path reaches its far cut.

Unfolding a directed cycle gives infinitely many columns by the same argument. The walk eventually makes its last supplied entry because the first list is finite. From that entry onwards it is an ordinary walk on a finite painted seed. Each column accounts for at most 2(2K−1) departures because it accepts at most K east and K−1 west arrivals. After t moves the largest x visited is consequently at least t/(4K−2) − 1. By the [formal velocity theorem](sweeps/README.md#from-old-reads-to-velocity), positive linear running radius forces a highway. Its x drift is positive since it remains on this side and crosses arbitrarily far cuts. All crossings are prefixes of the prescribed lists, so their count and span bounds persist. This argument avoids assuming the last visit to every column exhausts both lists.

Conversely a highway gives a cycle for some W. Far beyond the initial paint and transient, the crossing lists repeat up to vertical translation after shifting by the x displacement of a period. Their spans therefore have a common finite bound, and the actual columns supply the arrows.

## Deciding a fixed crossing cap

The unknown W can be removed with two searches. At stage n ≥ 1 set

    W(n) = 3(n+1)(2K−1).

Build G(K,W(n)). Answer yes if there is a cycle. Answer no if there is no path of n arrows. Otherwise increase n. These graph operations are finite, even when impractical. The function `decision` implements the procedure. The script checks K = 3, obtaining no at n = 2 with W = 45. As K increases, graph size can rapidly exceed available memory.

**Why no is sound.** An exact path of n arrows, at any span, uses at most (n+1)(2K−1) distinct heights across all lists. Compress the gaps between *all* those heights together, retaining 1 and replacing larger gaps by 2 or 3 of matching parity. This preserves every vertical step, equality of read locations, and parity. After renormalisation it still gives a path of n arrows within W(n). The use of one compression for the full path is essential.

**Why the procedure terminates.** Suppose there are paths of arbitrarily large length. Their half-plane executions use at most K supplied entries into x = 0. Take a subsequence of lengths tending to infinity with the same number of supplied entries. Pass to a further subsequence on which each pairwise difference of entry heights is constant or tends to infinity in absolute value. This uses only finitely many pairs. Group entries whose differences are constant. Distinct groups separate without bound.

Run each group's chronological injections in its own fresh half-plane, retaining all writes within that group, translating heights to put its first entry at zero. If every excursion in all groups returns, the finitely many supports have finite extent. In every sufficiently late path the translated supports would be disjoint between groups. By induction on entries its whole execution would then stay at bounded depth, a contradiction. Therefore there is a first nonreturning excursion in the combined order. Every fixed prefix of it occurs in sufficiently late paths by the same separation argument applied to that prefix and the earlier returning excursions. In particular no cut ever exceeds K east crossings in this infinite excursion. The field at its start has finite paint. The same linear-radius argument now gives a highway and hence a cycle at finite W, eventually detected by the search.

Thus a failure to find a cycle for all n forces some finite path exclusion. A cycle says nothing by itself about reaching the same highway from a completely blank start.

## Uncapped tests for LLRRL

Instead of listing words up to K, one can recognise their allowed prefixes by the field left behind after each completed excursion. Impose span upper bounds on a few adjacent cuts. Process every possible next supplied entry at x = 0 and follow the actual ordered crossings until return or the first span violation. After a return retain the resulting state as a vertex and the entry as an edge. This graph can merge infinitely many histories. A guard failure invalidates a computation. A completed finite search gives a bound for **all** entry counts.

The following tests allow arbitrary injections of the correct parity at x = 0 into a half-plane initially blank. Write sⱼ for the span on cut j. The largest x shown counts landings up to but excluding the first span violation, including prefixes of unfinished excursions. Subsequent cuts have no restrictions.

| Span assumptions in order from cut 0 | Largest x possible under the test |
|---|---:|
| s₀ ≤ 3 | 5 |
| s₀ ≤ 4, s₁ ≤ 5 | 4 |
| s₀ ≤ 7, s₁ ≤ 4 | 4 |
| s₀,s₁,s₂,s₃ ≤ 5 | 4 |

For example if x = 5 is attained, the last row forces a pair of crossings six or more units apart on one of the first four cuts. Their heights do not need to be monotone or belong to a common strip. The same tests apply after translating to any fresh cut and rotating by a quarter turn.

On any eastward highway the spans form a periodic sequence sufficiently far out. Each is at least four. A span of four has a predecessor of at least eight and a successor of at least six. Every four consecutive spans include one at least six. In particular **the mean span over a spatial period is at least 21/4**. Start with five per cut and add one for every cut with span at least six. Each deficit at a four is paid by its distinct predecessor's unused surplus above six. At least a quarter of the cuts earned the extra one.

### Reproduction

[spans.cpp](spans.cpp) translates the interval for cut 0 to [0,w] where w is its specified bound. Either parity of input heights is allowed in a separate run. Each return must land within the interval as well. The checker retains the running height extrema for every other cut reached. Only the specified bounds reject an extension. The [table](spans.csv) counts distinct reached states, returning and rejected extensions, maximum physical duration of one extension and greatest x before rejection.

A completed extension consists of pairs of moves, one vertical and one horizontal. In each visited column every departure height lies on one of its incident cuts, as an arrival or as a departure. Thus the two intervals enclose all its writes. The checker stores the whole field between their extreme heights, at most 21 base-five digits per column in this calculation. Twelve more bits record the lower height and width for its left cut. The value fits because 5²¹·2¹² < 2⁶⁴. Unused columns have zero codes. All other codes have nonzero low bytes. The exact packed states are compared after hashing. No higher column or more distant height is silently discarded.

Run in a writable directory with a few hundred MiB of free memory. The [explicit graph examples](ordered.csv) and the span closures are separate checks. The latter give the uncapped results. These calculations are outside Lean.

```sh
python3 -B ordered.py > graph-check.csv && diff -u ordered.csv graph-check.csv
c++ -std=c++17 -O3 -Wall -Wextra spans.cpp -o spans
./spans > span-check.csv && diff -u spans.csv span-check.csv
```
