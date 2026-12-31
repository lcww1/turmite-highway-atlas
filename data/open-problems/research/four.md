# LLRRL must retreat four levels in each direction

[Register](../../../OPEN_PROBLEMS.md) · [Three levels](seams.md) · [Two exceptional trips](two.md) · [Source](four.cpp) · [Calculation](four.csv)

Start north on blank. Measure the [active face](rings.md) using one of x, −x, y or −y. For m ≥ 4, **between the first visits to m and m+1 the chosen coordinate reaches m−4**, provided the next record exists. This statement concerns each coordinate's own record times.

For the maximum norm there is a second possibility. **Either the radius reaches m−4 or the walk crosses every cut around the square** in this interval. In the latter case the active face attains each of x, −x, y and −y at least m−3 during the interval. Reaching opposite sides in this sense for unbounded m would preclude a translating tail. The calculation leaves open whether the second case can occur from blank. Neither conclusion gives an unbounded retreat depth or a logarithmic radius bound.

## Four levels

Write H, G, C, B for levels m, m−1, m−2 and m−3. Suppose the walk does not reach m−4. Start immediately before the move reaching m. Keep the [three-level tiles](seams.md#tiles-and-their-shared-faces) with the same upper cuts at noncorner G faces. Add a lower cut at B under each of these. A cut is crossed by a handoff of control between tiles, either upper or lower. The two copies of a shared face record successive pieces of its port order.

For r = m−1, a top-side cut at (x,r) has lower face (x,r−2). An ordinary tile between x and x+2 now includes one port of each of BL = (x,r−2) and BR = (x+2,r−2). The top-right corner tile includes the remaining outward port of the shared B = (r−2,r−2). Rotate for other sides. At r = 3 the two cuts on a side have one ordinary tile between them. No two corner tiles are adjacent for r ≥ 3. A signed coordinate uses a line of ordinary tiles.

Here are the listed ports in counterclockwise order. Each number denotes an edge, at both ends. Crossing resumes after the reverse incidence. Unlisted outward blocks at level H open m+1 on their third pass as before.

| Face | Ordinary | Corner |
|---|---|---|
| L | 3 0 | 5 0 |
| H | 0 1 | 0 1 |
| G | | 1 6 2 7 |
| J | | 2 3 |
| R | 1 2 | 3 4 |
| C | 2 3 4 5 | 4 6 5 8 |
| F | | 7 |
| BL | 4 | |
| BR | 5 | |
| B | | 8 |

C now has all four ports listed. Its initial marked degree is even because C is inactive and away from home. At B the top outward ports run northeast then northwest, or southeast, northeast, northwest at the top-right corner. Thus progressing **left** at the lower cut goes directly to the next outward port. Progressing **right** passes the inward block. At a corner this passage skips the middle outward port, recorded by a pass straight through the corner tile, with one lower rightward handoff at each bounding cut. A leftward passage processes the middle port as usual.

## Restrictions at B

No visit to m−4 means the inward edges at B can only be read from B. Each rightward passage through that inward block must scan every such edge without switching faces. From any initial colour, at most three consecutive reads avoid 2 and 3. Thus each cut has at most three lower rightward handoffs. An odd number of marked outward edges at B forces a marked inward edge, by the initial even degree. This rules out any such passage at that face.

Each initial cut label contains the type (ordinary to ordinary, before a corner or after a corner), the upper outward colour, the upper inward mark adjusted for the source as in the [three-level proof](seams.md), and one lower parity bit. An ordinary tile writes the initial BR mark on the right. A corner tile passes the incoming bit to the right after adding its own B mark modulo two. At an ordinary tile's left end the incoming bit therefore counts the marks of all outward edges at BL other than its own, modulo two. Admit a lower rightward input only if this bit equals its own mark. The comparison at the ordinary receiver suffices even when the preceding corner used the pass-through. This gives 3 × 3 × 2 × 2 = 36 initial labels.

## Why a line suffices

On the infinite strip, every crossing of a particular cut must reverse the direction of its previous crossing, even if the two crossings have different heights. Whenever control leaves a tile and later returns, it must return at the end through which it left. The same statements hold around the square if at least one cut has no handoffs at either height. Unroll at that cut. The pass-through at a corner counts as two consecutive crossings in this description.

If no cut is unused, each side has a crossing at an upper or lower face, whose coordinate in that side's direction is r or r−2. This includes the shared B for a pass-through. These are actual active faces. Hence all four signed coordinates attain at least m−3. In a translating tail the positions consist of finitely many offsets translated repeatedly by a fixed displacement, and active faces remain within one unit of the head. Some signed coordinate is then bounded above, proving the stated consequence for unbounded m.

## An exhaustive test without a chosen word limit

A label consists of its initial metadata followed by the chronological word of handoffs. Symbols 0, 1, 2 and 3 mean upper right, upper left, lower right and lower left. Start with the 36 empty words, one per initial label. The [checker](four.cpp) performs the following iteration.

1. Enumerate every tile with initial colours as above, the unique possible local starts or no start, and every allowed sequence of inputs. The global source can be an ordinary L or a corner G. An inactive tile is a possible endpoint at every stage. Incoming words must already belong to the current list. An active tile runs up to an output or an opening. Local scan cap exhaustion raises an error.
2. If an allowed output would leave the list, record the attempt before appending the symbol. Similarly record an opening. Other allowed outputs are appended and return control to an inactive tile. Every recursive extension grows a word within the finite list.
3. Use the inactive left-to-right pairs as directed edges, keeping a count of sources, at most one. For a terminal tile with labels l, r and source count s, test reachability from (r,s) back to (l,1). For the infinite line, close the finite history far out at identical unused blank labels on both sides. The graph relaxes global chronology and the number of tiles.
4. A compatible opening fails the test. For every compatible attempted output, add its extended label to the list. Repeat until no label is added.

**Why the last round decides the question.** A real history with an unused cut would have a first handoff outside the final list or would reach the opening with all handoffs inside the list. Immediately before either event, the sender is terminal and all other tiles are inactive. The adjacent labels agree, and exactly one tile has the source. The recorded event must therefore have passed the reachability test. Neither event is possible in a successful final round. This argument needs no assumption that every included word is realisable.

In [round 18](four.csv) there are **4,149 labels**, the longest with 14 handoffs. There are 196,895 inactive pairs without a source and 15,268 with one. No compatible opening or new label remains. A separate JavaScript enumeration using strongly connected components agreed on all 18 label counts and the final pair counts. The C++ checker uses direct graph searches. As a control, dropping just the initial even-degree condition at C admits a compatible opening at 3,825 labels. Such a compatible diagram need not be a real trajectory.

## A bound on the number of right turns

Let τ(m) denote the first visit to face radius m. For every m ≥ 12 with τ(m+1) finite, the interval (τ(m), τ(m+1)] contains **at least 19 right turns**.

* If every cut is crossed, the x coordinate attains both at least m−3 and at most −(m−3). Each right turn changes x by one and left turns leave it fixed. Thus at least 2(m−3) ≥ 18 right turns occur. Their total is odd because each changes the radius by one and the net change is +1.
* Otherwise the radius reaches m−4. Count inward switches across four distinct boundaries. At least two go from m to m−1 because the opening at m+1 requires three visits to the opening face, as in the [two-ring argument](rings.md#why-opening-needs-an-eighth-read). That argument also gives four switches from m−1 to m−2. The [two exceptional trips](two.md) give at least two from m−2 to m−3. Finally at least one goes from m−3 to m−4. In total at least nine switches go inward and at least ten go outward.

In the first T moves from blank, at most ⌊T/2⌋ turns are right. At each cell the sequence is a prefix of repeated LLRRL, with at most half right turns in every prefix. Summing the interval bounds gives a bound on the maximum face radius through T of **max(2, ⌊T/38⌋)**. The [direct replay](trips.py) verifies at least 19m right turns by τ(m) for m from 3 through 12, including 93 at τ(3) and 72,104 at τ(12). The result for later records now follows by induction. In particular τ(m) ≥ 38m for all m ≥ 3 that are reached. The half bound applies from blank. It need not hold on each separate record interval. The resulting estimate is still linear in T.

## Reproduction

Use C++17 and Python 3.10 or newer in this directory. The commands perform the finite calculation, its control and a separate million-move blank simulation.

```sh
work=$(mktemp -d)
c++ -std=c++17 -O3 -Wall -Wextra four.cpp -o "$work/four"
"$work/four" >"$work/four.csv" && diff -u four.csv "$work/four.csv"
"$work/four" --control
python3 -B trips.py | diff -u trips.csv -
```

The [simulation](trips.csv) includes 39 signed and ten radial intervals with m ≥ 4. All 49 have depth at least four. This is a finite observation for the radius. The general result above retains the alternative of crossing every cut. Both general statements use the finite calculation and have no Lean formalisation here.
