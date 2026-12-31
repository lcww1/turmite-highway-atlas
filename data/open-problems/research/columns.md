# LLRRL · A column cost from blank

[Open problems](../../../OPEN_PROBLEMS.md) · [Four levels](four.md) · [Finite replay](columns.py) · [Results](columns.csv)

The [25-entry calculation](fresh.md) gives a stronger bound for m ≥ 4. The previous factor 86 also gave a finite-time bound with an additive constant. The independent column proof follows.

**At the first visit to active-face radius m ≥ 3, at least 42m physical moves have elapsed.** This improves the previous 38m from blank. It applies even before any putative highway begins. For eventual translation specifically the [external period factor](../../sweep/excursions.csv) of 86 for LLRRL is stronger.

## Two adjacent sites

Use the [face convention](rings.md). Rotate about the origin so a signed face coordinate reaching m points east. Recomputing faces in this frame shifts that coordinate by k = 0 for east or north and k = 1 for west or south, as follows by substituting the four headings. The cut from signed level j−1 to j is the physical column x = j−1+k. A right turn at any of its sites switches across that cut. A left turn preserves the active face.

Fix 2 ≤ j < m and count departures through the move reaching m. The head starts strictly west of column x and lands strictly east. Arrival axes are fixed by chessboard parity. Call horizontal arrivals O and vertical arrivals E. Each O departure takes a vertical step to an E site in the column. Every E departure is paired with the preceding O departure. Thus the total number of departures here is even.

At the first opening of signed level j+1, the source face H has first coordinate x+1. Its two outward ports have only been read from H. At each visit before opening, at least one inward port is marked by the [odd-degree argument](rings.md#the-two-rings). A visit can scan each outward port at most once. Three visits to H are necessary, hence at least five switches across the two inward sites. Some inward site P = (x,y) has switched at least three times and has at least eight reads.

Suppose both vertical neighbours of P have at most four reads. Every read of P pairs with a read of one of those neighbours. Hence P has exactly eight, each neighbour has exactly four, and all their vertical steps are paired with P.

* **P is O.** Then H = (x+1,y). Its other inward site B = (x,y−1) always receives a downward move from P. It is always read from H. Before opening, entry into H must therefore use P. To reach an outward port from this entry the walk must first scan B on a left turn. Four reads of B supply just two lefts. Three are needed.
* **P is E.** Now H = (x+1,y+1). The other inward site A = (x,y+1) always sends downward to P. Its first two reads turn left, so each requires arrival from the east, from H. Thus A is unread before first visiting H. First entry uses P from below on its third read. The first two reads of P also came from below. The two fresh outward ports turn left, then A turns left, then P on read four turns right, leaving H. The second read of A still requires arrival from H. The lower neighbour can supply only one more arrival at P, whose fifth read is left. There is no way to re-enter H before opening.

Both cases contradict the opening. A vertical neighbour of P therefore has at least five reads.

## Summing the cost

At a site with n = 5q+r departures and c right turns, the excess n−2c equals q plus entry r of (0,1,2,1,0), numbering from zero. This is at least q plus one if c is odd, and at least q otherwise.

The adjacent pair accounts for at least two units of q. The net number of switches across the cut is one, so at least one site has odd c. The column excess is at least three, hence at least four by evenness. There are m−2 such columns. The final cut contributes at least one by odd flux. The origin is separate from these columns and has at least 35 reads by the first visit to radius three, at move 263. It contributes at least seven. All other contributions are nonnegative.

By the [19 right turns per level bound](four.md#a-bound-on-the-number-of-right-turns), the cumulative number of right turns at τ(m) is at least 19m. Thus

**τ(m) ≥ 2·19m + 4(m−2) + 1 + 7 = 42m.**

This paper argument inherits the finite computation used for the 19m bound. Run `python3 -B columns.py` to check the initial count and every signed column attaining each record through one million moves, and compare with [columns.csv](columns.csv).

## A weaker target than logarithmic growth

Write D(t) for the active-face radius. It differs from the physical head norm by at most one. Between τ(m) and the move before τ(m+1), D stays at most m. The running head radius can gain at most two there. Thus arbitrarily long intervals of this form give arbitrarily long record gaps by [height_windows and bounded_gain](sweeps/Windows.lean). A final infinite interval would do too. For example, splitting a window of length 3L into three pieces of length L forces at least one flat piece.

Conversely, eventual bounded gaps between face records force linear growth in maximum head displacement and therefore a highway by the [velocity theorem](sweeps/README.md). Equivalently, on a highway the head's running radius stays within a fixed error of a positive linear function, so such windows have bounded lengths. Unbounded gaps would settle the LLRRL part of OP-08. A fixed column cost alone gives no such conclusion.
