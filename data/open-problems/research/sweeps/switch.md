# Word 1 · Regeneration at both switches

[Open problems](../../../../OPEN_PROBLEMS.md) · [Twelve-row pattern P](epochs.md) · [Moving edge](edge.md) · [Switch checker](switch.py) · [Single-column test](frontier.md)

**The change from medium turns to long–short pairs follows from a sparse western input five rows before the change.** The reverse change uses exactly the same input except at the right end. Both statements hold for every scale t = 384·2ᵏ, k ≥ 0. They are conditional on the incoming field. We have checked these inputs in seven complete doublings from blank. Their recurrence in general remains open.

At scales t ≥ 49,152 we can continue from either switch through the first **12,240 returns** of the new phase. On the blank walk this takes the north record to **110,543 at move 123,473,891,750**. The computation uses literal western steps and the proven eastern and sweep updates. A separate [test with two kinds of blocks](#eastward-passages-without-the-switch-assumptions) needs no return.

## What is proved

Use the [word 1 release conditions](epochs.md#the-checkpoint) including the sweep and eastern invariants, with virgin column u = −1 from depth 2 down. Write u = x+n, d = n−y, W = X+n. The following table defines the local stage number r separately for each switch. Start at r = −5. A row of the turn sequence is consumed before increasing r by one.

| Incoming mask | n | Initial W | Turns forced | Western output |
|---|---|---:|---|---|
| M(t) | 3t−1+r | t+21 | M M M M M L S | Q(t) at r = 2, width t+23 |
| S(t) | 2t−1+r | t+16 | S L S L S | P(t) at r = 0, width t+21 |

Here M, L and S denote turns of 14, 30 and 6 moves. At each contact the [moving edge proof](edge.md) excludes all forbidden first exits and supplies the next release. P(t) is precisely the original twelve-row pattern. Q(t) is the new fourteen-row pattern at depths 2 through 15. A doubling of scale p uses M(p) followed later by S(2p). The M switch produces the first two turns of the alternating phase. The S switch is followed by the [first medium turn theorem](epochs.md#the-first-approach-at-every-scale).

### Input at r = −5

Use stationary columns c = u−r. The western input begins at c = 5. [The masks](masks.txt) give required old colours in rows starting at depth 2. A dot is completely free. Use half-open column intervals.

| Part | Placement | Required sites |
|---|---|---:|
| Left | [5,72) | 622 |
| Patch | [j−16,j+24) for j = 96,192,…,t/2 | 371 each |
| Background | All remaining pairs from 72 to t−32, excluding patches | 16 per pair |
| M right end | [t−32,t+26) | 613 |
| S right end | [t−32,t+21) | 493 |

In particular the **entire common part** requires only the first eight rows at background columns, with local exceptions at the left and at logarithmically many patches. No initial site below depth 20 for M or 21 for S is required. At t = 384 the masks use 3,577 and 3,457 cells respectively. [before.in](before.in) contains full representative rows, including the free cells. Its fields are left end, one repeated background letter, patch and the two right ends. The last line is used only for S.

For Q(t) read [after.in](after.in) in the same stationary coordinates. Its six fields are the left end [−2,72), background letter before the last patch, ordinary patch, last patch, background letter after it and right end [t−32,t+21). The patch intervals are unchanged. The output P(t) uses the same decomposition with c = u. Its left end includes the j = 48 patch of the original description, and each 14-letter patch starts at j+5 inside its 40-column block.

### Proof by joining columns

The [finite calculation](switch.py) uses the reference t = 384 for both switches. In stationary coordinates (c,e) = (u−r,d−r) it retains every write. Sites to the left of the input are virgin on introduction. It checks each first landing at W, the turn mask and every western departure in the turn. All pre-contact steps remain in the western box. The eastern argument supplies column X itself. The next sweep resets depth 2 beginning at u = −1 to ACF followed by E. It leaves the western sites at new depths ≥ 3 unchanged in stationary coordinates. This follows from [the top-row update](gates.md#formation-of-the-third-row) and [the seven release steps](exits.md). All inserted columns are in the uniform E region, outside the reach of the release and turn. Each input colour queried before its first write is saved, including any initial cell used in the output comparison. [masks.py](masks.py) verifies the identical requirements on every copy of a given type, and agreement of the two incoming masks up to the right end.

At a cut c, list the depth of every crossing before contact in time order, positive east and negative west. The checker verifies these exact lists at **every** join of the blocks in the table.

| r | Left of or at the start of the last patch | At or beyond its end |
|---:|---|---|
| −5, −3, −1 | 8, −9, 8 | 8, −9, 8 |
| −4, −2 | 9, −8, 7 | 9, −8, 7 |
| 0 for M | 9 | 9, −8, 7 |
| 1 for M | 10 | 8 |

For the first five rows the lists agree everywhere. For the long and short turns the final patch converts one list into the other. This explains the separate last patch in Q.

For any larger t, use full columns of the reference left end, as many background pairs and ordinary patches as required before the last patch, then the last patch, the remaining background pairs and the translated right end. For each approach, adjacent pieces agree on their shared crossing list. At every crossing they have consumed the same prefix of that list. The receiving piece must expect its next arrival on this side, since it was either never entered and lies to the right, or the head stayed on that side since its previous exit. Depth and heading determine the pose. A visit uses only the piece's own colours until its exit. Thus the recorded visits replay in order, with their own earlier writes and regardless of all free cells. Finitely many visits are available. The only terminal visit is the landing at X. Once there, the last piece has spent its entire list, including the last eastward arrival from its neighbour. This was that neighbour's last departure. Induction to the left exhausts every piece. Hence **all writes** needed at the next stage agree.

All lengths inserted are even, preserving the parity of W and of the top sweep. The translated caps are disjoint from the inserted blocks. The same induction applies through the stated turns, including the comparisons to every output cell. The argument is on paper with finite local checks, outside Lean.

## Continuing from each switch

For the larger uniform result use the reference scale b = 49,152. The [prefix checker](extend.py) starts separately from P(b) at local row 0 and Q(b) at local row 2. In the first case count rows from the S switch at 2b−1. In the second count from the M switch at 3b−1. It verifies every approach up to and including local row 12,239. The box, mask, cap and clock checks come from [the epoch calculation](epochs.md#the-seven-finite-doublings). The storage coordinates subtract the initial stage offset. Only departures with d ≤ r+13 are permitted, so that initial depths beyond 13 for P or 15 for Q are never read.

For each approach it compares the complete signed lists on either side of each of three stationary blocks. These are the ordinary patch [b/4−16,b/4+24), the next two background columns, and two more background columns starting at b/2+48 for P or 3b/4 for Q. The first two blocks share a cut. Every list is nonempty. For Q, the first two alternating turns have already been supplied by the switch proof.

| Reference | Local rows | Patch crossings | Adjacent pair | Farther pair |
|---|---|---:|---:|---:|
| P | 0–12,239 | 14,778 | 14,778 | 36,720 |
| Q | 2–12,239 | 14,776 | 14,776 | 14,774 |

Totals describe the [results](extend.txt). Equality was checked separately on every row. To obtain a larger scale t, insert (t−b)/2 columns immediately after the ordinary patch. Build these columns from background pairs and ordinary patches with centres j = b/2, b, … strictly below t/2. This shifts the previous last patch to t/2. Insert another (t−b)/2 columns of the farther background at its original cut, moving the right end to its required position. At every stage the western turn remains strictly east of the last insertion. All copies receive E on the new depth 2 and retain their deeper writes. The joining proof therefore supplies the identical number of returns at every larger scale. As a smaller control the same construction at b = 6,144 runs through row 1,487.

**Remaining induction.** For t ≥ 49,152 the medium rows still to control are r = 12,240 through t−6 counted from P(t). Their target is the incoming M(t) mask five rows before the next switch. For the alternating rows in the same range counted from n = 3t−1 the target is S(2t). Horizontal insertion alone does not extend the number of certified rows as t increases.

## What a single approach proves

The switch and prefix checks also test the first landing at u = W−1 on each approach. The very next two steps reach W. This property is preserved by insertion because the right end replays its visits in order. It follows that **arbitrarily large incoming masks of either kind at the release pose would suffice even without the eastern invariant**. Require just the western mask, the blank wall at u = −1 from depth 2 down and a south-facing head at (0,2). Apply the first approach only. All previous positions since that start were strictly west of W−1 and the wait is at least W−1 moves. The [formal one-column theorem](Pair.lean) now applies. No claim that such starts recur is used in the proof of either switch.

The first field of [extend.txt](extend.txt) is the shortest such wait in each reference calculation, followed by b, the input pattern, exclusive row limit, three crossing totals, maximum current d and maximum d−r, then elapsed north-record clocks at the penultimate and last endpoints. The two large runs give minimum waits 196,735 from P and 98,415 from Q. These minima concern the finite runs. Only the P run at b = 49,152 has been connected to blank.

## Eastward passages without the switch assumptions

The following independent implication works anywhere in word 1. Use depth increasing downwards. Take any finite string of the two blocks below and put them side by side. Start at the first column at depth 8 facing east. Require two right turns available at depths 9 and 8 on the column just to its west, one at each site. Inside each block require only the [listed turns](tiles.txt) on successive departures from each individual site. A dot is free. These are constraints on starting colours under cyclic increment. The [checker](tiles.py) gives witnesses from the background and columns 22 through 33 of an ordinary patch, counted from zero.

Write L for an entrance from the left at depth 8, R for one from the right at depth 9. An output to the right is at depth 8 and an output to the left at depth 9. In this table letters describe sides.

| Width | Sites constrained | First visit | Second | Third |
|---:|---:|---|---|---|
| 2 | 6 | L → R in 4 | R → L in 4 | L → R in 4 |
| 12 | 79 | L → L in 18 | L → R in 124 | R → R in 22 |

The first encounter with a wide block sends the ant back through all intervening narrow blocks. It turns around at the preceding wide block on its third visit, or on the two prepared sites at the left if there is no such block. The intervening narrow blocks now pass it forward on their third visits. It crosses the wide block on its second visit. This proves progress by induction, even with consecutive wide blocks or no wide blocks at all. No previously exhausted block is needed.

On first entry into the last block the next two moves advance one column in either case. The walk since starting this test was strictly west of that column until entry. Thus strings of **unbounded total width** on the walk imply the [single-column hypothesis](frontier.md) and hence arbitrarily long record gaps. This allows repeated reversals, arbitrary spacing and unknown paint outside the used sites. Occurrence at unbounded widths on the blank walk is open.

## Evidence and clocks

The [instrumented replay](switch_replay.py) checks both full incoming templates and Q, in addition to the P output, for each of the seven previous doublings. Its totals agree with [epochs.csv](epochs.csv). Those data informed the templates.

The last such output gives P(49,152) at north record 98,303, clock 98,127,975,434. For this reference scale the continuation from P adds 25,345,916,316 moves, giving the stated new record. The preceding elapsed clock was 25,343,658,146. Adding the even top sweep of 8·110,542+5 moves to the preceding record clock gives the strict west record at move **123,472,517,921**. The subsequent climb gives an opposite east record. By [opposite_records](RecordGaps.lean), onset plus period would have to exceed the earlier clock. The large Q calculation starts from a prescribed pattern and contributes no time to this blank result.

## Reproduction

Run in a writable copy beside the other sweep scripts. The local checks use Python. The two prefix sizes use below 1 GiB of grid memory per job. The optional seven full comparisons need up to about 1.7 GiB per job.

```sh
set -e
python3 -B masks.py > local.txt
diff -u masks.txt local.txt
python3 -B tiles.py > blocks.txt
diff -u tiles.txt blocks.txt
python3 -B extend.py > extend.cpp
c++ -O3 -Wall -Wextra -std=c++17 extend.cpp -o extend
for b in 6144 49152; do
    for name in P Q; do
        python3 -B extend.py "$b" "$name" > input.txt
        ./extend "$b" "$name" < input.txt
    done
done > prefix.txt
diff -u extend.txt prefix.txt
python3 -B switch_replay.py > check.cpp
c++ -O3 -Wall -Wextra -std=c++17 check.cpp -o check
head -1 epochs.csv > runs.csv
for p in 384 768 1536 3072 6144 12288 24576; do
    cat dyad.in > input.txt
    python3 -B switch_replay.py "$p" >> input.txt
    ./check "$p" < input.txt >> runs.csv
done
diff -u epochs.csv runs.csv
```
