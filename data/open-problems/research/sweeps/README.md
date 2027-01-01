# OP-06 · Two growing sweeps

[Open problems](../../../../OPEN_PROBLEMS.md) · [Earlier timing work](../README.md) · [Kernel replay](kernel.txt) · [Finite results](stats.txt)

See the [two switch proofs](switch.md) and the [single-column criterion](frontier.md). For word 1 see the [twelve-row checkpoints and weaker speed test](epochs.md) and the [four patch states](stair.md).

The [lower-field induction](turns.md) now reduces the [first-exit test](exits.md) to one western contact. The [four boundary counts](gates.md) give another sufficient test.

**One sufficient condition for either word is arbitrarily long strings of just two pieces, in any order.** They can occur anywhere in the walk. The formal implication is [runs_force_plateaux](Sweeps.lean). The observed sweeps contain both pieces. Proving that their lengths are unbounded remains open.

## From old reads to velocity

Write A through E for old colours 0 through 4. Both literal words begin LLRLR. Each piece starts facing north in its local frame and ends two cells to the west facing north.

| Piece | Old reads | Moves |
|---|---|---:|
| S | `AACC` | 4 |
| T | `AABDBBCBDDDC` | 12 |

Take the first departure on the westernmost column of the last piece. Its old colour is nonzero. No earlier departure in that piece was there and all previous pieces stayed strictly east of this column. A run of k pieces therefore supplies a nonzero read with no matching position in at least the previous 4(k−1) moves. This uses positions before departures, so the last landing is excluded. Rotation does not matter.

[Sweeps.lean](Sweeps.lean) checks the projection of both pieces for every heading and proves the composition argument with the weaker age bound k−1. The hypothesis asks for runs of every length after every time threshold. Unbounded lengths suffice since a suffix of a run is a run. It imposes no periodicity on the choices and no record or box condition. The turns in `Reads` follow immediately from the first four letters of either word. [Windows.lean](Windows.lean) converts such late nonzero reads into arbitrarily long intervals without a radius record.

For valid finite seeds, [RecordGaps.lean](RecordGaps.lean) proves that arbitrarily late, arbitrarily long flat intervals of running maximum head displacement in the maximum norm are equivalent to absence of a highway and to limiting velocity zero. For mixed words they are also equivalent to failure of eventual bounded memory. This uses [the independent velocity formalisation](https://github.com/lcww1/turmite-lean/tree/94d12aba0a4ca32bb7e81cb36a8bcba0c94ec1c2/studies/velocity) of [McNamara's linear escape result](https://github.com/timClicks/turmite-autoresearch/blob/5bb9d76c815394e5b94321d708c6b95d2f9eec30/experiments/active/2026-12-record-speed/PROOF.md). The equivalences do not imply that the specific S and T runs are necessary.

## How a sweep prepares the next one

Use the original frame for word 1, `LLRLRRLLLRLLLLLLLLLRL`. Rotate the entire second walk, `LLRLRRLLLRLLLLRRLLLRR`, through 180 degrees. Suppose the first arrival on row n occurs at its right bound R, heading north, with left bound L. Row n is blank. In the observed family R−L is even. Start with the entry `AADBBBEC`, then (R−L)/2−1 pieces S or T, then a single A at (L,n), landing at (L−1,n) heading west. Here and below a bound includes landings.

The following is a local paper argument with a [finite checker](transfer.py). An anchor x denotes the current head column on row n. The entry needs B,D,C at columns R,R−1,R−2 of row n−1. It leaves C,C on the top at R,R−1, and D at (R−2,n−1). A piece at x needs D at (x,n−1) if it is T. Both kinds leave D at (x−2,n−1), providing this input to the next piece. S also preserves the incoming D.

| Piece | Needed at x−1,x−2 on row n−1 | Needed there on n−2 | Leaves at x,x−1 on n |
|---|---|---|---|
| S | C,C | unrestricted | B,B |
| T | B,B | D,D | C,C |

On the next row the corresponding anchor is x+1. Its input pair is exactly what the old piece left on top. Above S the new T also needs D,D on the old row n−1 at x,x−1. The incoming D and the first C read of S supply them. Thus **swap S and T at every position and append S** if the boundary conditions below hold. No assumptions on the lower field enter this calculation.

### Conditional return lemma

After the west landing suppose the walk eventually reaches row n+1. Up to that first arrival assume it stays between L−1 and R+1 horizontally, and makes no departures on rows n and n−1 strictly between L and R. These hypotheses suffice. In particular no separate hypothesis on the corner colours or the length of the excursion is needed.

* At (L−1,n) the column is virgin. The old sweep left B at (L,n) and D at (L,n−1). The next seven reads are forced to be `AADBBBE`. They leave C,C at L−1,L on top and finish at (L,n−2). These top cells supply the appended S.
* Arrival axes alternate at each step, as does chessboard parity. Each site has a fixed arrival axis. Before the first return to either left top cell, L−1 can only be reached horizontally from L. Column L must be reached from below. On C that northward arrival turns east into the forbidden interior. Hence neither top cell is revisited.
* At the right, (R,n) still has C and must be reached vertically. The site (R+1,n) can only be reached horizontally from R. First contact with the right pair must therefore come from below at R. The reads C,A force an east step and then the new north record at (R+1,n+1). They leave D,B respectively. The preserved (R−1,n) supplies C. This is exactly the entry condition.
* No other column can open row n+1 under the hypotheses. The bounds are now L−1,R+1. The piece table gives the entire next sweep.

The checker enumerates the local site histories and checks both observed parity transitions at n = 400,401. The checker also tests the full update for all 2,047 strings of zero through ten pieces, including the corner writes. The argument for arbitrary widths is the piece composition above. An infinite series of these returns would settle OP-06. The missing argument concerns the excursion below the two protected rows. The formal run criterion also allows interrupted sweeps and restarts.

## Finite test from blank

Both simulations start facing north in the physical frame. The north-to-west sweep for word 1 and the south-to-east sweep for word 2 avoid the irregular legs in the earlier work. For n ≥ 400 the tested tape was the parity prefix ([word 1](prefix1.txt), [word 2](prefix2.txt), even line first), then k copies of TS, then A.

| Word | L, R | k | Moves between records, even / odd n |
|---|---|---|---|
| 1 | −n, n | ⌊n/2⌋−1 | 8n+5 / 8n−7 |
| 2 | 86−n, n+20 | ⌊n/2⌋−30 | 8n−271 / 8n−259 |

Every preterminal position stays in the old box. Thus a sweep of duration d also gives d−1 moves without increasing the running maximum radius. This is an independent application of `box_passages`. Box extensions need not coincide with radius records.

The [test plan](plan.txt) records the local hashes after a 100-million-move pilot. Earlier edge data through eight billion were known. A fresh literal replay to **12 billion moves per word** reproduced all eight common event fields on all 10,619 published edges from seven to eight billion. It checked every read in the selected sweeps and recorded interior penetration in the intervening trips.

| Word | Rows n | Complete sweeps | Started at or after 8 billion | Clean intervening trips | Necessary onset + period |
|---|---|---:|---:|---:|---:|
| 1 | 400–34,428 | 34,029 | 6,291 | 34,028 | > 11,999,501,651 |
| 2 | 400–24,488 | 24,089 | 4,492 | 24,088 | > 11,999,593,392 |

For the last column use the latest pair of opposite records on an axis. If both times were at least onset plus period, comparison with the head one period earlier would force opposite signs for one displacement component. See `opposite_records`. The bounds allow a late onset or a long period. No finite count here settles the infinite question or predicts the irregular leg's duration.

## Reproduction

Run in a writable copy of this directory. The C++17 runner checks its coordinate limits and uses several GiB of RAM. Run sequentially. The analysis fetches the two [pinned archives](https://github.com/lcww1/turmite-field-atlas/tree/06a4f642a058911fde0a5d2a0a92a03bbcd33b63/data/short-sweep/mechanisms/columns/transfer) if absent and checks their Git blob identities.

```sh
python3 -B transfer.py
c++ -O3 -Wall -Wextra -std=c++17 sweep.cpp -o sweep
mkdir run
cp prefix1.txt prefix2.txt run/
./sweep 1 12000000000 run
./sweep 2 12000000000 run
python3 -B analyse.py > reproduced.txt
diff -u stats.txt reproduced.txt
```

The final physical endpoints (x,y,heading,visited sites) are (13228,34422,N,1186183088) and (24394,21588,S,1193488406). Score rows describe the trip preceding that sweep, except the first row which has no preceding sample. The sweep test includes its terminal A. The finite traces are external to Lean.

For the Lean supplement use the linked velocity revision, its staging procedure in `studies/velocity/check.py` and Lean 4.37.0. Build Applications in the staged project. Copy the three new modules there. The reported checks reused the prepared dependencies and kernel-replayed the new modules. All three report only propext, Classical.choice and Quot.sound.

```sh
export LEAN_PATH="$PWD:$(lake env printenv LEAN_PATH)"
for module in RecordGaps Windows Sweeps; do
  lean -j1 -s65536 -o "$module.olean" "$module.lean" || exit 1
done
leanchecker --verbose RecordGaps Windows Sweeps
```
