# LLRRL must retreat three levels between records

[Register](../../../OPEN_PROBLEMS.md) · [Two-ring argument and conventions](rings.md) · [Excursion criterion](README.md)

**Further results.** The walk needs [at least two exceptional trips](two.md). A [four-level argument](four.md) strengthens the directional conclusion and gives an alternative for the radius.

**Result.** Start the literal rule LLRRL north on blank. Let D be the maximum norm of the active face. For every m ≥ 3, if the walk first reaches m+1, then **between the first visits to m and m+1 it visits m−3**. This also holds separately for each of the four signed face coordinates x, −x, y and −y.

For example, the first radius 3 occurs at move 263. The walk has to return to face (0,0) before it reaches radius 4 at move 533. The statement concerns the active face. A return to this face need not restore the head, heading or grid.

The proof uses a finite calculation with no time limit on the walk and no upper bound on m. It is a computer-assisted argument, with a [Python checker](seams.py). There is no Lean formalisation of this result here.

## A stronger statement about the return

Write C for level m−2. Consider a trip from C down to m−3, ending on the first return to C. Call it retraced if it crosses the **same edge** out and back with prior colours 2 and 3 respectively. It can wander below C for any length of time.

**At least one trip is not retraced.** In particular, if m ≥ 4, either the walk reaches m−4 or some trip returns to a different face at level C. This does not imply a net shift across multiple trips.

For the last implication, suppose a trip stays at m−3 until it comes back. Every switch changes height by one, so there is only one active face during this stay. If the trip entered on 2, the same edge is marked and a return on it uses 3. If it entered on 3, that mark is removed. The active face away from home has another marked port, so the walk must switch away before reaching its entry port again. At home (possible when m = 3), a cleared edge needs four further reads on 4, 0, 1, 2 to switch. That would require four consecutive nonswitching scans at each of the other ports, which is impossible. Two different exit and entry edges at a single face have different neighbours.

## Reduction to three levels

Use the [face coordinates and mark invariant](rings.md). The four ports around a face scan counterclockwise. On reading an edge, increment its colour modulo five. With prior colour 2 or 3, change faces across the edge. Continue at the port after that edge on the resulting face. A colour-3 edge is marked. The edges crossed an odd number of times are exactly the marked edges. Away from the starting face, only the active face has odd marked degree.

Start immediately before the move which first reaches m. Write G for level m−1 and H for m. The active G face is the source. Outward ports at each G face have the same colour, one of 0, 1 and 2, because every earlier scan of this consecutive block was complete and nonswitching. At the source the walk is about to read its first outward port on 2. All H outward edges are blank.

Suppose every trip below C before the first visit to m+1 is retraced. Record only scans involving the three levels C, G, H. Keep the colours of the C–G and G–H edges. The omitted ports behave as follows.

* **At C**, a retraced trip returns to the same face and advances to exactly the next port. Hidden colours can change, including through reads from below. But the trip preserves every mark on the boundary below C. The two crossings of its own edge cancel, and a nonswitching read of any other boundary edge cannot change its mark. No other edge of the three levels can change during the trip.
* Initially all C faces are inactive and away from home. An odd number of marked G edges at such a face implies a marked inward port. This prevents completing its inward block under the retracing hypothesis. Reading that marked edge would start a trip on 3. At every other C face the checker allows **unlimited** passages through the inward block, forgetting the hidden colours. This enlarges the set of possible histories.
* **At H**, the unlisted outward ports form one consecutive block. Until the first switch outwards they are always scanned together, since arrival is through a G port. The first two passes return to the next listed port. The third starts by opening m+1. This is the first type of terminal event in the check.

## Tiles and their shared faces

Cut the three levels at each noncorner G face. Go clockwise. Consecutive cuts enclose either an ordinary tile on one side or a tile around a corner. Each cut splits a face into two consecutive pairs of ports. Write L and R for the left and right ends in the direction of traversal around the ring. These labels are positions in a tile, independent of the letters of the rule.

Here are the two layouts used by the checker. The coordinates show a top side and its next corner for m−1 = 5. The lists give the neighbouring faces at successive ports.

| Face | Ordinary coordinates | Ordinary list | Corner coordinates | Corner list |
|---|---|---|---|---|
| L | (−1,5) | C H | (3,5) | C H |
| H | (0,6) | L R | (4,6) | L G |
| G | | | (5,5) | H C J F |
| J | | | (6,4) | G R |
| R | (1,5) | H C | (5,3) | J C |
| C | (0,4) | R L | (4,4) | R G L |
| F | | | (6,6) | G |

H, J and F are all on level m. Unlisted blocks at C and at the outer faces follow the displayed lists. Reaching the end of L or R sends control to the first listed port of the other half of that face in the adjacent tile. Crossing an edge within the tile always resumes *after* the reverse incidence, even if that immediately ends a list.

To see that this covers every size, put r = m−1. On the top side the noncorner G faces have x coordinates −r+2, −r+4, …, r−2. Adjacent ones are separated by two. The top-right corner tile runs from (r−2,r) to (r,r−2) through (r,r). Translate the displayed layouts and rotate by multiples of a quarter turn. At m = 3 each side has just one cut, so four corner tiles suffice. For a signed coordinate there are only ordinary tiles along an infinite line.

## The finite calculation

Each tile records two boundary labels. Each label consists of an initial outward colour, a bit for an inward mark and a chronological word of handoffs at the cut. A clockwise handoff is `>`, the opposite one `<`. Adjacent labels must agree, including direction. For a noncorner G face its two inward marks agree if inactive and differ if it is the source. The checker complements the L bit at a source, so ordinary equality of labels enforces both cases. A corner G face has only one inward edge. It is marked exactly when that corner is the source. A source starts at L's H port or at the corner G's J port, the first outward port in each case.

The checker enumerates all allowed initial colours and runs the local scans exactly under the relaxation above. An inactive tile can next receive input from either end. The checker imposes no global schedule on these choices. An active tile runs until it sends a handoff, attempts a forbidden traversal at C, or opens m+1.

**Why six handoffs suffice.** Stop at the first attempted seventh handoff across *any* cut, or the opening of m+1, whichever comes first. A seventh handoff is the second type of terminal event. Its sender records the attempt but does not append a seventh symbol. The receiver has not processed it. Thus every earlier handoff occurs in the words of both neighbours. This proves that a finite search for the two events suffices, without assuming the handoff bound.

Every tile other than the terminal tile ends inactive. There is exactly one source, possibly in the terminal tile. Regard a pair of labels as a directed edge from left to right. A real history would give a closed walk with one source and one terminal event. The checker allows the two tile shapes in any order and ignores global timing between distinct cuts. These relaxations can only add candidates. For a signed coordinate, close the finite history artificially at two distant unused cuts. Both labels have colour zero, no mark and an empty word, since the walk up to that time has finite support.

The [replayed output](seams.txt) gives the following counts of distinct pairs of labels. Each pair of columns separates tiles without and with the source. For the seventh handoff the identity of the sending side is no longer needed once both labels are known.

| Tile | Inactive | Inactive, source | Opening | Opening, source | Seventh | Seventh, source |
|---|---:|---:|---:|---:|---:|---:|
| Ordinary | 2,143 | 370 | 62 | 56 | 364 | 125 |
| Corner | 2,879 | 1,160 | 118 | 111 | 559 | 409 |

For each terminal edge, search from its right label back to its left using only the inactive edges and counting the source at most once. There is **no closed walk with exactly one source** in either terminal case. Removing the mark restriction at C as a control admits a compatible closed walk, which need not be a real trajectory.

This proves the claim. If every trip were retraced, a finite prefix ending at the first terminal event would have supplied exactly such a closed walk. Since m+1 is reached, the exceptional trip must also finish before the next record. This establishes a depth-three retreat from the first visit to m, for every m ≥ 3.

## How much work can precede the trip?

For the maximum norm, there are 4(m−2) cuts. Before the first exceptional trip begins, the same stopped-prefix argument bounds total handoffs by 24(m−2). The checker takes at most 24 internal loop iterations on any tile visit. Each iteration accounts for at most four physical reads from levels C or higher, allowing three omitted ports and one listed port. A visit interrupted by the first exceptional trip satisfies the same bound up to that interruption. Starting with the move that reaches m, at most **96 · (24(m−2) + 1)** such reads precede that trip. Its duration and the time already spent *below* C are unrestricted. This is a bound on reads in the three levels only.

The fixed depth leaves the [logarithmic-growth criterion](README.md) open. The next question is whether the transfer to a different C face can be ruled out without a visit to m−4, and eventually whether the retreat depth is unbounded.

## Reproduction

Run the following from this directory with Python 3.10 or later. The first command performs the finite proof calculation. The second is an independent check on the first million physical moves from blank, without tile decomposition.

```sh
python3 -B seams.py | diff -u seams.txt -
python3 -B trips.py | diff -u trips.csv -
```

The [54 completed record intervals](trips.csv) include 11 for the maximum norm and 43 for signed coordinates. In every one the walk returns from some trip at a different boundary face. This observation is stronger than the general conclusion and is only a finite check. In the CSV, `depth` measures the largest drawdown between records. `exceptional` includes trips that return along the same edge with different colours, and `changed_face` counts trips whose endpoints at level C differ.

A Codex agent developed the local enumeration. Two Python implementations agreed on all six sets of label pairs for each tile shape. The checker here constructs incidences from coordinates. Claude Code reviewed the reduction and the checker, and agy examined omitted trips and the home-face exception.
