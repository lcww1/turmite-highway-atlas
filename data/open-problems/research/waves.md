# LLRRL · Why counting across two cuts fails

[Fresh cuts](fresh.md) · [Explicit histories](waves.py) · [Counting code](crossings.py) · [Table](crossings.csv)

Can the [25 forced returns](fresh.md) be extended to all budgets by descent? The natural idea is to show that some slightly deeper cut has fewer entries. **Either of the next two cuts can have more entries, even simultaneously and in a single connected history.** This rules out this particular descent. The ordered crossing test below is still available.

Use a fresh half-plane x ≥ 0 with arbitrary east entries at (0,y), y even. Keep all the writes. Each excursion stops on first landing at x = −1. Let N₀ be the number of entries and Nⱼ the total number of east crossings into x = j. Count the physical moves from entry through return, omitting the supplied initial crossing at x = 0 for each excursion.

If min(N₁,N₂) < N₀ held for **every finite prefix** with N₀ positive, a first arrival at depth d would require at least ⌊d/2⌋+1 entries. Indeed, restriction to any deeper half-plane is again a fresh history, after translation and possibly an odd shift to reset the height parity. While there are at least two more columns to go, step to a cut one or two columns farther on with strictly smaller positive count. This would force quadratic time to reach large physical distances, by summing over fresh cuts along the final direction, even from finite paint. It would also exclude a translating tail. The completed histories below disprove the premise. One can stop just before the final west crossing with the same counts.

## Exact families

Use n ≥ 1 and let P(n) be the list 0,0,−2 followed by two copies of each of 2,4,…,2n in increasing order. Concatenate height lists, without resetting any cell.

* A(n) takes P(n), then 0,−2,0,0,0.
* B(n) takes P(n), then 2n+2,0,−2,0,0,2n,2n+2,0,0, then six copies of −2.
* C(n) takes A(n), then B(2n) with **every** height increased by 2n+6, then one entry at 2n+2.

| History | N₀ | N₁ | N₂ | N₃ | Physical moves |
|---|---:|---:|---:|---:|---:|
| A(n) | 2n+8 | 3n+4 | n+2 | 0 | 20n+40 |
| B(n) | 2n+18 | 2n+10 | 3n+7 | n+3 | 28n+116 |
| C(n) | 6n+27 | 7n+15 | 7n+10 | 2n+3 | 76n+166 |

All Nⱼ for j ≥ 4 vanish. A(4) gives equality on the next cut. A(5) gives 19 entries there from 18. B(12) gives 43 on the second cut from 42. **C(18) gives 141 and 136 from 135**, and both excesses grow without bound. No claim is made that a blank whole-plane walk supplies these entry heights.

### Tape proof

The [checker](waves.py) gives a compact formula for the old colours read during every excursion in A, B and C. For each proposed tape, leave the head facing east at the supplied point to begin. Turn right on 2 or 3 and left otherwise. The test is that every cell sees 0,1,2,3,4 cyclically starting at 0, that every departure is inside and that the landing after the tape is outside. These tests suffice by induction on moves.

Here is the extension of the tape test to all n. In each of A and B separately, the variable part of the preparation simply adds two entries on each new even row followed by one read one row higher per entry. In the later tapes every repeated four-letter block starts facing west and has the following form. Coordinates in the table are relative to the start of one block.

| Old colours | Start | Departures in order | End offset |
|---|---|---|---|
| 2200 or 3311 | west | (0,0), (0,1), (1,1), (1,2) | (0,2) |
| 4433 | west | (0,0), (0,−1), (1,−1), (1,−2) | (0,−2) |

The heading is restored after each block. The first two increasing runs start at (0,2) and contain n and n−1 blocks. In A the final two runs start at (1,1) and (0,2n) with n increasing and n−1 decreasing blocks. In B the next two runs each start at (1,1) with n+1 and n increasing blocks, and the last two start at (2,0) and (1,2n+1) with n+1 increasing and n decreasing blocks. For n ≥ 12, cut at y = 12. All the fixed parts of the tapes are below y = 8 or above y = 2n−8, as seen by adding the offsets in the table and following the fixed end strings. Around the cut each increasing or decreasing run visits a repeating list of sites and colours of period two in height. At a common row of two consecutive blocks the two departures have different x coordinates. The order between runs is fixed by the tapes. Thus replacing n by n+1 inserts a further copy of the two central rows with exactly the same per-cell colour lists, translating the upper end by two. The preparation also inserts its two entries before the later traversals. No x changes under this insertion. This proves the tape test by induction from n = 12, with smaller cases checked separately.

In A and B every two-read preparation touches the first long traversal in the entry column, and all other excursions share an entry site with that preparation. A(n) ends with highest touched row 2n+2, and the shifted B(2n) has lowest row 2n+3. So these two histories run independently. The final entry of C reads 1221013003, touching both pieces at (0,2n+2) and (0,2n+3). Its ten moves depend only on these end patterns. This proves connectivity under overlap of departed sites. Counting east steps in the displayed blocks and fixed ends gives the table. Its physical clocks can also be checked from 2N₀+4(N₁+N₂+N₃) by alternation.

### Earliest failure on the first cut

[The enumeration](crossings.csv) through 20 uses the connected-history search of [fresh.cpp](fresh.cpp). It adds the two counts of each placed component to the running counts of the new excursion, then records coordinatewise maxima by final state and support. The two maxima need not be realised together. Each is independently exact because a future continuation depends only on that state and support. Disjoint components have additive counts. At each level below 16, the maximum N₁ for a connected history is strictly smaller than N₀. Therefore no disconnected history at these levels gives equality either. At 16 equality is possible and at 18 strict growth first occurs. These conclusions include unfinished prefixes because the first 20 excursions always return and the counts cannot decrease on completion.

## A replacement using the order of crossings

For a highway from finite paint, orient the positive axis along a largest signed component of drift. Each far cut has an odd chronological list of crossing heights, alternating east and west, starting and ending east. Its number of east entries is at least 26 and bounded above by some K independent of the cut. Indeed each step of the translation period sweeps any particular cut at most once over all translates. The lists repeat up to translation after shifting through one displacement, sufficiently far from the initial paint and transient.

For fixed K, make a finite directed graph. Label a cut by the ranks of its crossing heights with ties preserved, and the gaps between sorted distinct heights, keeping 1 exactly and replacing larger gaps by 2 if even or 3 if odd. The first east height is the local parity reference. Keep the full chronological order.

An arrow from a left cut to a right cut means that one blank column can process both lists. Start with the first east arrival from the left. In the column read the arrival site, take a vertical step, read the second site and take a horizontal step. The outgoing crossing must be next on that side. If there is another crossing on that side, it supplies the next arrival. Otherwise require final departure to the right with both lists exhausted. The rule for the next arrival follows because a walk outside a column cannot get to the opposite side without passing through it.

To test an arrow, enumerate joint heights of both lists with minimum 0 and successive distinct gaps 1, 2 or 3. Enforce the two labels, the parity of arrival axes and the physical reads. This is finite. Any real pair of lists can be compressed to this range by applying the same gap reduction to their union. This preserves ties, unit distances, ordering and parity differences, hence all vertical moves, repeated reads, and both projected labels.

A highway therefore gives a directed cycle. **Acyclicity for every K would suffice** to exclude a highway and settle the LLRRL case by the velocity and first-return results. A cycle in this relaxation alone would not certify a walk. The graph test is a proposed proof route. No acyclicity claim is made here.

## Reproduction

Run from this folder in a writable copy. The first command checks n = 1 through 100 and 1000 for all three families. The enumeration adds two columns to the existing search without changing the earlier state equality test.

```sh
python3 -B waves.py
python3 -B crossings.py > expanded.cpp
c++ -std=c++17 -O3 -Wall -Wextra expanded.cpp -o expanded
./expanded 20 > actual.csv && diff -u crossings.csv actual.csv
```
