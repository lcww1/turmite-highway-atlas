# Two period-220 highways for LLRLRL

**12 December 2026.** [Illustrated record](../../rules/06/LLRLRL.md) · [Physical trace](../traces/LLRLRL.csv) · [Ten-billion-step output](direct-10b.txt) · [Interactive comparison](https://lcww1.github.io/turmite-highway-atlas/llrlrl.html)

Gajardo, Lutfalla & Rao, [*Ants on the highway*](https://doi.org/10.1007/s11047-025-10018-9), *Natural Computing* **24**, 497–509 (2025), use the zero background in their negative observation in §3, p. 503. Theorem 3 (§5, pp. 505–506) varies the initial pattern. We find a highway from blank, and reproduce their construction for prepared starts. The difference concerns the specific zero-grid observation. We have no evidence about its cause or about the authors’ implementation. We did not repeat their random perturbation census.

[Tim McNamara’s December 2026 certificate](https://github.com/timClicks/turmite-autoresearch/tree/9f933d66bcbdf405a81095a7c95a655773cf95b4/experiments/archive/2026-12-05-llrlrl-highway) precedes this comparison. His [archived word](../coverage/evidence/llrlrl-blank-start.txt) matches our 220 reads. His y coordinate increases southward. The Atlas uses east and north positive. This entry illustrates a previously covered rule.

## Blank start and exact clocks

Time t counts completed updates. At t = 0 the ant is at (0,0) facing north on a zero grid. Read c, turn right for 2 or 4 and left for 0, 1, 3 or 5, write (c+1) mod 6 at the departure site, then advance one unit (Definition 1, p. 498). A global rotation or translation of this blank start only rotates or translates the trajectory. The trace records colours before writing.

With drift D = (−2,2), compare times t and t+220. The last failures are as follows.

| Observable | Last failure t | At t | At t+220 | First permanent match |
|---|---:|---|---|---:|
| Position plus D | 1,076,356,697 | (−707,600) | (−709,600) | 1,076,356,698 |
| Incoming heading at translated position | 1,076,356,698 | S | N | 1,076,356,699 |
| Read at translated pose | 1,076,356,749 | 1 | 0 | 1,076,356,750 |

The last two different colours both specify L. This is how the path can already be periodic. The replay checks every intervening comparison backwards from a certified full cycle. A larger period cannot extend an onset further back. Any competing period must preserve the primitive tail and so be a multiple of 220, with the corresponding multiple drift. Repeating that comparison carries any putative earlier match into the certified tail, forcing the 220 comparison there and hence at the earlier clock.

### Why the cycle continues

At T = 1,076,356,750, the pose is (−709,599,N), reading 2. At T+220 it is (−711,601,N). Let S consist of the 63 departure sites of this block. At T, 28 carry nonzero symbols. The first visit to each site in the CSV gives its entry colour. For the 31 sites z with z+D in S the final symbol at z+D equals the entry symbol at z. For the other 32, the entry colour is zero and every site farther along the forward ray is blank. These are the pattern and leading-background conditions of Definition 2 (pp. 499–500).

More explicitly, put F = ⋃ₖ≥₀ (S + kD). On the actual blank replay, the field after the block at z+D equals the field before the block at z for **every** z in F. The checker compares each ray to the edge of the allocation. Every earlier move stayed within the guarded allocation, so both fields beyond it are zero. Since F+D ⊆ F, the same comparisons propagate by determinism for every subsequent block. The wake can retain arbitrary marks outside the future read set.

The colours at offsets 0, 20, 44 and 110 are 2, 3, 1 and 3, giving turns R, L, L and L. Every proper divisor of 220 divides 20, 44 or 110. Thus neither the turn nor the colour cycle has a smaller period. A smaller translating path period would repeat the turns.

### Direct comparison at the paper’s horizon

10,000,000,000 − T = 40,562,014 × 220 + 170. Translating row 170 gives (−81,124,738, 81,124,630), N, colour 3. A separate C++ walk executed all ten billion updates. It stored the measured first period and compared all 8,923,643,030 remaining reads against it. Each matched. The endpoint also matched the prediction. Its coordinate map gives every cell a unique slot, aborts on leaving the allocated region, and never wraps, skips cycles or discards history. The strip allocation exploits the known direction only to save memory. The full-prefix Atlas check independently ties the CSV to the blank start.

## Verifying the prepared family for every n

The construction below uses Fig. 14 (p. 508). Rows increase **down** the drawing for this argument. The red arrow starts at column 8, row 3, facing west, with origin at the upper left of the bounding rectangle. The checker transcribes the numeric pattern, taking n two-column links between the end pieces. The zero-link case is checked directly, avoiding any need to interpret a negative repeat count in the text of the rebound.

In [verify_llrlrl.py](../../tools/verify_llrlrl.py), the proposed colour word is A Bⁿ C Dⁿ E Fⁿ G Hⁿ I, with D and H both called BACK in the code. Construct the path from the prescribed symbols first. Each proposed read is then checked against the starting colour plus the count of earlier visits to that cell, modulo six. Induction in chronological order identifies the proposed path with the true walk.

| Block | Reads per copy | Entry (column, row, heading) | Exit | Columns touched |
|---|---:|---|---|---|
| A | 84 | 8,3,W | 8,7,E | 1–8 |
| B | 12 | 8,7,E | 10,7,E | 7–9 |
| C | 4 | 8,7,E | 8,5,W | 8–9 |
| D | 4 | 10,5,W | 8,5,W | 9–10 |
| E | 100 | 8,5,W | 6,7,E | 0–8 |
| F | 4 | 6,7,E | 8,7,E | 6–7 |
| G | 30 | 6,7,E | 7,6,W | 6–9 |
| H | 4 | 9,6,W | 7,6,W | 8–9 |
| I | 2 | 7,6,W | 6,5,W | 7 |

The table gives the leftmost copy of each repeated block. Add 2j to its columns for 0 ≤ j < n, in increasing order for B,F and decreasing order for D,H. Shift C,G by 2n. A,E,I stay fixed. The endpoints concatenate for every n, giving 220 + 24n moves and drift (−2,+2) in the drawing, hence (−2,−2) east/north. The factor `50` occurs once inside A, never inside the other blocks and never across a join. The cyclic colour word is primitive for every n.

**Why five finite checks suffice.** The following is a paper reduction with executable finite cases. For n ≥ 4, record at each column its initial symbols including outside markers and its ordered list of proposed visits (row and symbol). A repeated visit template occurs at x = b + 2j, where b belongs to the appropriate range in the table, 6 ≤ b ≤ 10. Thus:

- At x ≤ 8 the upper bound on j is automatic. The record is independent of n.
- At 9 ≤ x ≤ 2n+5 every matching parity is present. The record depends only on parity. Within each block the order follows the order of j, breaking ties by the template’s internal order.
- At x ≥ 2n+6 the lower bound is automatic. The record depends only on x−2n.

The fixed blocks, the right-end blocks and the initial row strings obey the same partition. To check all reads and compare the final colour with the shifted initial pattern requires only the two records at x and x−2. At n = 4 represent the pair by columns m and m−2, choosing m = x for x ≤ 10, m = 11 or 12 according as x is odd or even for 11 ≤ x ≤ 2n+5, and m = x−2n+8 otherwise. This preserves both records including exterior zeros. The support is an interval on each row. The right endpoints never decrease and the left endpoints decrease by at most one over two rows. A ray moving two columns left and two rows down therefore cannot re-enter after leaving. All forward background cells are initially zero. This proves the reduction to n = 4 plus the separate cases 0, 1, 2 and 3.

### Separating the two 220 cycles

Each has colour counts (50,43,38,32,32,25) in order 0 to 5. Even the sets of cyclic factors of lengths 1 to 5 agree. At length 6, the blank cycle alone has `054540` and `354545`. The zero-link cycle alone has `354540` and `054545`. These differences survive any phase choice or rotation of the lattice. Of 220 alignments the best agrees at 125 positions, when prepared offset 202 is paired with blank offset 0. The blank trace is distinct from this particular construction. No novelty claim is made.

## Reproduction

Run from the Atlas root with Python 3 and a C++17 compiler. The first command checks the finite patterns and trace. The replay is necessary to certify arrival from blank. The optional last three commands independently execute the full horizon and require about 1.4 GB of RAM.

```sh
python3 tools/verify_llrlrl.py
c++ -std=c++17 -O3 tools/replay.cpp -o /tmp/atlas-replay
python3 tools/verify_llrlrl.py --replay /tmp/atlas-replay
c++ -std=c++17 -O3 tools/check_llrlrl_10b.cpp -o /tmp/atlas-ten
/tmp/atlas-ten > /tmp/atlas-ten.txt
diff -u data/period-220/direct-10b.txt /tmp/atlas-ten.txt
```

**Review scope.** Before inclusion, an independent AI reviewer located the period from the journal statement without the candidate clocks or prior code. A second AI reviewer checked the definitions, the diagram transcription, the propagation argument and the column reduction. The separate full-horizon implementation and the Atlas replay were run again. These are computational checks and a mathematical argument, without external human peer review or proof-assistant certification.
