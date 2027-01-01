# Word 1 · Twelve rows at each doubling

[Register](../../../../OPEN_PROBLEMS.md) · [Moving edge](edge.md) · [Entrance counts](stair.md) · [Lean endpoint criterion](East.lean) · [Checkpoint data](epochs.csv)

**Seven finite doublings reach north record 98,303 at move 98,127,975,434.** Only twelve rows of the initial western field enter any of those calculations. From the proposed checkpoint at *any* scale we can prove the first approach. From scale 6,144 onwards we can prove the first 1,500 successive returns uniformly. We still need to prove that the checkpoint regenerates at the next scale, or to find sufficiently long passages some other way.

## A weaker target for both words

Write x(t) for the east coordinate in the [normalised frame](README.md). For a valid walk from finite paint with initial letters LL, **it suffices that**

    10 (x(b) − x(a)) − (b − a)

**is unbounded above** over some intervals a ≤ b. Then there are arbitrarily long gaps between radius records, the velocity is zero and there is no highway. There is no condition on the path inside an interval or on how it ends. For example a strip carrying the head east across m columns in 2m moves contributes 8m. Even an additional cost of 7m moves would leave m.

[East.lean](East.lean) proves this implication via [RecordGaps.lean](RecordGaps.lean). Beyond all initial paint, the first entry into a fresh column is eastward. Two left turns send the head back west. Re-entry takes at least four moves and each site there still has colour at most one. Two more left turns force the same delay. Even from the third entry it takes two moves to advance. This proves a global bound on 10x(t) − t. On a highway, subtract the period from both endpoints as long as a is at least onset plus period. The expression is unchanged by translation. Now a is bounded and the global bound controls b's contribution, a contradiction. The [kernel replay](east-lean.txt) covers the implication. Neither word is yet known to meet its premise for arbitrarily large thresholds.

## The checkpoint

Take word 1, LLRLRRLLLRLLLLLLLLLRL. At scale p = 384·2ᵏ with k ≥ 0 start on row n = 2p−1. Use the [release](exits.md) after the top sweep and seven more steps, with the fixed 65-move climb condition. Keep the [eastern corner](east.md) and [moving edge](edge.md). Use coordinates

    u = x+n,   d = n−y,   W = X+n = p+21,   X = 22−p.

The head is at (0,2) facing south. Column −1 in u is blank from depth 2 down. At X the extra K at depth 8 is required. The intact IFEEEE columns extend from X to n−30. The corner covers the remaining columns to the east.

Define P(p) on 0 ≤ u < W and 2 ≤ d ≤ 13. Each line of [dyad.in](dyad.in), in order of depth, gives four fields. Letters are old colours beginning at A for zero.

* Place the 48-letter left end and fill the rest with the single background letter.
* At u = j+5 place the 14-letter patch for j = 48, 96, 192, …, p/2.
* At u = p+4 place the 17-letter right end.

There is no requirement below these twelve rows in the western interior. The [base check](dyad.py) simulates from blank to the first north record 767 at move 6,092,622. It checks the sweep, release at move 6,098,758, visited bounds, handoff, corner, western template and edge X = −362.

**Doubling conjecture.** From this checkpoint the next 2p contacts pass the moving-edge test with p medium turns followed by p/2 long–short pairs. The next release then has P(2p). In the stronger version tested here no western departure reads below the original depth 13. The first p turns reduce X by p and keep W fixed. The other p keep X fixed and increase W by p. Thus the candidate endpoint has exactly the correct geometry. Closure would give unbounded record gaps by the first-exit argument. Even sporadic occurrences of the start of the checkpoint would suffice as follows.

## The first approach at every scale

The following is a paper proof with fixed local tapes in the function `launch` of [dyad.py](dyad.py). Coordinates in this section are (u,d).

1. The fixed first 91 reads use only columns −1 through 21 and depths 2 through 11. They give (22,9) east.
2. At depths 8,9 from column 22 through p+14 the pairs are FI or EK. This follows directly from the two template lines. Column p+15 has FG. The upper turn is always R and the lower L. Entering east at depth 9 for even u or 8 for odd u gives the next column in two moves. Thus (p+16,9) east is reached after 2p+79 moves. **Just the launch and unbounded widths of such two-row passages would suffice**, even without the eastern invariant, the rest of P(p), or a return.
3. The twelve reads KGGHLHHIMIIJ use only columns p+15,p+16 and give (p+14,9) west. Put a = p/2+16. From a through p+14 all initial pairs were FI, now GJ. Read JG for even columns and GJ for odd columns going west, arriving at (a−1,8) west. Here the last EK of the final patch has become FL. Read FE to reach (a,7) east.
4. Read EH for even columns and HE for odd columns through p+14. From (p+15,8) east the fixed 72-read suffix visits only p+15 through p+20 at depths 5 through 9. It reaches (p+21,6) east. The last two western columns have FE from depth 6 upwards and LHGEEEE from depth 8 upwards, respectively. These give the medium turn.

All fixed pieces use identical translated inputs at every scale, including the writes of earlier pieces. The two variable return passages each cross p/2−1 columns. The western cost to contact is 4p+161.

## Why 1,500 rows extend to all larger scales

Use **stationary** column numbers c = u−i, where i counts returns from this checkpoint. A cut numbered c is just before column c. For each approach up to the first contact at X, write down every horizontal crossing of a selected cut, recording current depth and direction in order. The [insertion check](pump.py) at p = 6,144 verifies equal lists at the two ends of each block below, separately for each of the first 1,500 approaches.

| Half-open block | Initial contents | Total crossings per end |
|---|---|---:|
| [1536,1560) | One patch with margins | 1,808 |
| [1560,1562) | Background | 1,808 |
| [3120,3122) | Background | 4,500 |

**Insertion lemma.** A block between the start and the target with matching lists can be copied any number of times in series, provided the copies start with the same colours on the sites used. In fact blocks with the same lists can be joined in any order. Equality includes every reversal. Some entries immediately bounce back.

To prove this, split the recorded walk at all these cuts. In each piece keep its ordered visits, from entrance to departure. Adjacent pieces agree on their shared crossing list. At a crossing, both have consumed the same prefix of that list. The receiving piece must expect its next entrance from this side. Before its first visit the head is on its left, and after each exit the head stays on that side until re-entry. The matching depth and direction therefore start the prescribed visit. Induct on departures, retaining all writes. There are finitely many visits, and the only terminal one reaches X. At termination the rightmost piece has used its full history. It has therefore consumed the last east crossing from its neighbour, which was that neighbour's last departure. Continue to the left to see that all copies finish their full histories. This is the same ordering principle used for [LLRRL](../ordered.md).

To build P(p) for p ≥ 6,144 from the reference, put h = p/2−3072. Insert h columns at cut 1560, using background pairs and copies of the first block starting at 3072, 6144, … strictly below p/2. These inserted patches start five columns into their blocks. All intervening lengths are even. The original last patch shifts to p/2+5. Insert another h background columns at original cut 3120, bringing the right end to p+4. This gives the required input exactly.

Throughout the 1,500 approaches the release is left of every insertion. The edge and the local turn are right of all of them. The turn and the contact data translate unchanged there. At the next release each stationary column keeps its writes with depths increased by one, and the new depth 2 in these blocks is uniformly E. Thus every copy is ready for the next approach by induction. The right end has shifted by 2h and the left end is unchanged in stationary coordinates. All western bounds remain valid and the eastern proof applies at the new n. This proves 1,500 returns for each such input, with no extrapolation of crossing equality to later rows.

## The seven finite doublings

[epoch.cpp](epoch.cpp) runs the literal western walk to X. It checks confinement and the colour requirements of [the moving edge](edge.md), then performs the western part of the turn, retaining its writes. At X and farther east the earlier strip and corner calculation supplies all reads. Those columns never re-enter the western domain because X is nonincreasing. The next sweep and release replace depth 2 by ACF followed by E in the western region beginning at u = −1. The new column −1 is virgin below. All other western sites at new depths ≥ 3 come from the preceding release and excursion, with u and d each increased by one. The [handoff](exits.md) touches no such sites in the west.

The row buffer has p+128 slots. The index for (u,d) at stage i is (i+2−d) modulo the buffer height, with column index u−i+2p+2. A departure must have −1 ≤ u < W, 2 ≤ d ≤ i+13 and d < p+130. Hence it never consults an overwritten level, an unknown initial depth or a point below the permitted rectangle. The extra mask and turn checks stay at depths 2 through 8. The duration guard of 100 million western moves per row is computational only. Any failed guard or comparison invalidates a run. At the end the checker compares all twelve western rows to P(2p).

| Input p | Next north record | Physical clock | Deepest western departure from current top |
|---:|---:|---:|---:|
| 384 | 1,535 | 24,127,170 | 277 |
| 768 | 3,071 | 96,105,598 | 520 |
| 1,536 | 6,143 | 383,817,554 | 1,004 |
| 3,072 | 12,287 | 1,534,253,682 | 2,064 |
| 6,144 | 24,575 | 6,133,927,174 | 4,066 |
| 12,288 | 49,151 | 24,531,045,726 | 8,196 |
| 24,576 | 98,303 | 98,127,975,434 | 16,083 |

For the clocks, let r = n mod 2, b = X−(W mod 2), t be the western cost up to X, and l be the turn length 14, 30 or 6. The time from one north record to the next is

    (8n+12−12r) + t + 2(n−29−X) + 10 + 4(n−30−b) + l + (220−24r) + 65.

In order these are the top sweep through release, western approach, first crossing, first corner, two crossings strictly east of b, local turn, second corner and climb. The [table](epochs.csv) splits the totals for t at the change of regime. All 35,234 overlapping stages n = 767 through 36,000 agree with the direct [blank replay](flight.cpp) for the next record clock and the [patch replay](stair.md) for X and turn length. The schedule and templates were inferred using earlier data. These are external computations combined with paper arguments.

For n = 98,302 the previous trace line gives elapsed time 73,594,963,306 from record 49,151. Thus record 98,302 occurs at 98,126,009,032. After 8n+5 moves the sweep sets the west record −98,303. The later climb sets the opposite record +98,303. Hence [opposite_records](RecordGaps.lean) gives **onset + period > 98,126,795,453** for any highway of the blank word. No finite bound settles the question.

## Reproduction

Use a writable copy beside the earlier sweep checkers. The largest run uses about 1.7 GiB for the row buffer. To see n, X, turn length and cumulative time to the following record, append the argument `trace` after p and capture standard error.

```sh
set -e
python3 -B dyad.py > base.txt
diff -u dyad.txt base.txt
c++ -O3 -std=c++17 -Wall -Wextra epoch.cpp -o epoch
head -1 epochs.csv > actual.csv
for p in 384 768 1536 3072 6144 12288 24576; do
    ./epoch "$p" trace < dyad.in >> actual.csv 2> "trace-$p.csv"
done
diff -u epochs.csv actual.csv
tail -2 trace-24576.csv
python3 -B pump.py > pump.cpp
c++ -O3 -std=c++17 -Wall -Wextra pump.cpp -o pump
./pump 6144 < dyad.in > copied.txt
diff -u pump.txt copied.txt
```

For the formal criterion, use the [staged Lean project](README.md#reproduction) with RecordGaps built.

```sh
lean -j1 -s65536 -o East.olean East.lean
leanchecker --verbose East
```

For the [comparison](overlap.py), generate stair.csv as in [the patch replay](stair.md) and keep the seven trace files from the commands above. The separate full-grid replay needs several GiB of memory.

```sh
c++ -std=c++17 -O3 flight.cpp -o flight
./flight 1 36000 > w1.csv
python3 -B overlap.py
```
