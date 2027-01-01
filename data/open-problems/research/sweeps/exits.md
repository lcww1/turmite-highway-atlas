# OP-06 · A single first-exit test

[Open problems](../../../../OPEN_PROBLEMS.md) · [Sweep pieces](README.md) · [Lower-field induction](turns.md) · [Alternative boundary counts](gates.md) · [Lean](Exits.lean) · [Local checks](handoff.py)

**It suffices to prove where the irregular excursion first leaves a finite rectangle.** The exit exists. Given its location, the next climb, the long sweeps and the approach to the next irregular excursion are forced. The exit location is still unproved in general.

## Where to stop the regular calculation

Use the [normalised coordinates and old colours](README.md). Word 1 is unchanged and word 2 is rotated 180 degrees. Let n be the new top row, starting at 400. Begin at (R,n) facing north. A sweep reads `AADBBBEC`, its pieces S and T, then A.

| Word | (L,R) | Routine from the north record | Release pose |
|---|---|---|---|
| 1 | (−n,n) | Top sweep, then seven reads | (L,n−2) south |
| 2 | (86−n,n+20) | Top sweep, west sweep, then seven reads | (L+1,224−n) east |

The seven reads are `AADBBBE` in either case. The top sweep is as before. The west sweep starts at (L−1,n) facing west. Rotate the piece rule a quarter turn counterclockwise. Its initial piece string at n = 400 is `SSSTTTSTSTTSSS` followed by 136 copies of ST and one S. For both sweeps swap S with T at every position and append S on passing from n to n+1.

The west sweep has n−113 pieces. Its terminal A lands at (L−1,223−n) facing south. It takes 8n−907 moves for even n and 8n−887 for odd n. Extending the regular pattern around the bottom turn failed. Extrapolating the entire leg from rows 400 and 401 predicted 2,409 moves at row 408 where the walk took 2,421. We stop before that variable part.

## The remaining safety statement

At release use the following rectangle of integer sites.

| Word | Horizontal interval | Vertical interval |
|---|---|---|
| 1 | [L−1,R−2] | [−n,n−2] |
| 2 | [L+1,R−2] | [−n,n−2] |

The walk must leave by the no-finite-trap theorem for mixed words. Before leaving, the field inside can change without restriction.

In the simplest version require the first outside position to be **(R−1,n−14)** when n plus the word number is odd and **(R−1,n−16)** when it is even. The heading is necessarily east.

There is some freedom. Begin with k = 3. In an odd phase one may lower k to any positive integer at most its current value. In an even phase keep k unchanged. The required exit depths are now 4k+2 in the odd phase and 4k+4 in the even phase. Retain the selected k for the next transition. All measured cases used 3.

## Why the local update closes

From that exit the following reads lead to (R+1,n+1) facing north. The first four steps open column R+1. The climb takes 17+16k moves and stays on columns R−1 through R+1.

| Phase | First 16 reads | Then | End |
|---|---|---|---|
| Odd | `DECBAADCEFEDBBFC` | k copies of TS | A |
| Even | `BECAAADBBBECAACC` | k copies of TS | A |

Concatenate the climb with the next row's routine through release. At each site list its old colours in order. The first colour is required at release on row n. Later colours must increment successively. In an odd phase also carry **B,A at (R,n−4k−3), (R+1,n−4k−3)**. These sites are untouched by the concatenation and needed at the next even entrance.

The release condition consists of these requirements, the stated pose and no past head position outside [L−1,R] horizontally or above n. Require the lists for all allowed choices at that stage.

1. Every required site is outside the excursion rectangle. The corresponding colours survive until the exit. Sites beyond the visited bounds are blank.
2. The prescribed tape is now forced by induction on departures. Every colour required at the next release comes from the last write, an untouched carried cell or the previous virgin exterior. The horizontal bounds grow by one at either end. The check includes all allowed transitions between k values.
3. [The checker](handoff.py) tests both parities at n = 400,401 and two further repetitions of each. For arbitrary n use insertion. Two updates append TS to each piece string. The alternating suffix allows insertion of TS anywhere at a matching phase in its interior. Going from n to n+2 stretches the top strip by four columns and the west strip by four rows. Cut each growing strip near coordinate zero, far from its ends. The right and left ends shift horizontally by +2 and −2, and the upper and lower ends vertically by +2 and −2. The corner histories translate unchanged. Around each cut the per-site lists repeat with period four by the [piece table](README.md). A piece reaches at most two sites forward and two rows inward. The lists include both pieces' visits at a shared site. Old and new strips have this same periodicity, including their one-site relative offset. Thus the supply and separation checks repeat throughout the inserted band. Both strips already contain more than ten full repeats on each side of the cut at n = 400. This insertion argument is on paper.
4. A separate sparse Python replay checks the full initial release condition from blank at move 1,694,384 for word 1 and 2,814,373 for word 2.

## Why this proves the implication

All sites of the rectangle have maximum norm at most R, already attained at the north record. The horizontal distance to the exit is 2n−1 for word 1 and 2n−68 for word 2. Hence the irregular part supplies a growing interval with no radius gain.

[Exits.lean](Exits.lean) proves existence of a first exit from any finite list of cells for every mixed valid walk. Its `exit_plateaux` theorem takes an initial release, enclosure within the existing radius and the implication from every first exit to progress and the next release. Take stage n−400, and use physical east for word 1 or physical west for word 2. The distances above exceed the stage number. The result gives arbitrarily long flat intervals, hence no highway and zero velocity by [the equivalence](RecordGaps.lean). The concrete release checks, tape induction and numerical data are outside Lean. The general safety premise remains to be proved.

A different sufficient test uses [local boundary counts](gates.md) and allows other exit positions. Two cells below the third row already suffice to break preservation on a prepared field. Proving either test from blank needs information about the lower field.

## Finite evidence

The [direct simulation](flight.cpp) starts from blank. It checks every regular read and stops on the first incorrect exit. All 61,202 tests passed with k = 3. The last column follows from the two opposite horizontal records by `opposite_records`. The entrance time plus the period must exceed the earlier of the two times.

| Word | Departing rows | First exits | Final physical clock | Onset + period |
|---|---|---:|---:|---:|
| 1 | 400–36,000 | 35,601 | 13,113,807,870 | > 13,113,366,985 |
| 2 | 400–26,000 | 25,601 | 13,528,817,042 | > 13,527,984,173 |

These bounds are conditional on the external replays. Earlier data through 12 billion moves per word were available when choosing the test. The simulation has explicit memory and time guards. A guard failure would invalidate that run. It implies no theoretical time limit.

Run in a writable copy with several GiB of available memory. The [summary](results.txt) includes hashes of the complete tables.

```sh
python3 -B handoff.py
c++ -std=c++17 -O3 -Wall -Wextra flight.cpp -o flight
./flight 1 36000 > w1.csv
./flight 2 26000 > w2.csv
python3 -B score.py > actual.txt
diff -u results.txt actual.txt
```

For [the kernel replay](exits.txt), build through Windows in the [same staged project](README.md#reproduction) and add the following commands.

```sh
lean -j1 -s65536 -o Exits.olean Exits.lean
leanchecker --verbose Exits
```
