# OP-06 · One western contact for each word

[First exit](exits.md) · [Eastern strip](east.md) · [Moving edge for word 1](edge.md) · [Replays](turns.txt)

**The part of the lower field east of the contact is controlled by induction.** The remaining problem is to prove that the first approach from the west stays in its box and supplies the indicated colours. This is still a condition on the two blank walks.

Use the normalised coordinates of [the eastern proof](east.md). Put H = n−h. Read three vertically adjacent colours from top to bottom on rows H+1, H and H−1. The three passages through an intact column change EFI to EGJ, EHK and finally FIK. Moving the reference row up by one supplies a fresh EFI. [Strip.lean](Strip.lean) proves the individual passage theorem for arbitrary widths using the literal two physical steps per column. The corners and their composition with the sweeps use paper arguments and finite checks.

## A weaker goal suffices for classification

[StripGaps.lean](StripGaps.lean) gives a separate sufficient condition. In the normalised frame it is enough that **arbitrarily wide EFI strips are entered correctly somewhere on the walk**. There is no assumption on the direction of escape, on the timing of the contacts or on what happens after each passage. There need not be a return. Even the upper E is unused on the outbound leg, although included in the theorem statement.

For a contact with n+1 columns, the first n take 2n moves, staying strictly west of the last column. The head then reads F or I there. This is a nonzero read with no visit to that site in at least the preceding 2n moves. Such reads preclude any eventual memory bound. The [record-gap equivalence](RecordGaps.lean) gives arbitrarily long intervals without radius growth, hence zero velocity and no highway. The formal theorem applies to both mixed rules in the normalised frame, from any valid finite paint. Establishing unbounded widths on the blank walks is open.

## Word 1

The [moving edge proof](edge.md) only needs a contact at X, initially −187. The intact columns run from X through n−30. At contact the short, medium or long turn is determined by at most five adjacent columns. Its choice determines the next X. In 35,601 transitions there were 23,505 medium turns and 6,048 long–short pairs. This predicts X = −23,692 at release 36,001. The final full release lies beyond the replay, which stops at the north record.

## Word 2

Here A = 20, H = n−4, R = n+20. Maintain the [eastern release conditions](east.md). Take the first exit from the western part of the rectangle, [L+1,A−1] × [−n,n−2]. The exit exists. Require the following at that instant.

1. The head lands at (A,H−1+p), p = n mod 2, facing east.
2. There is an integer b of parity n with b−7 ≥ L+1 and b+1 < A. Every column strictly between b and A has triple EGJ.
3. At (b,H) one of the [18 local colour tests](turns2.txt) passes. The test only inspects offsets in [−7,1] × [−12,1]. No sites farther down or farther west are prescribed by this turn.

### How to read the local tests

Each line spells old colours on a possible turn from (b,H−1) facing west. Follow the directions given by the word. At each distinct departure site require the first letter read there. At offset (1,−1) replace this first K by J, since the incoming westward pass will increment it once before the turn. These are conditions on the field **at the first contact with A**. They require no subsequent observation of the walk. Later letters at a repeated site must increment cyclically. [The checker](turns.py) verifies these facts, the allowed rectangle and the endpoint. The largest test prescribes 64 distinct cells.

### Why this suffices

The first contact forces the eastbound trip and the eastern corner turn. The head returns to (A−1,H−p) facing west. The intervening EGJ columns then turn into EHK, two moves per column. The parity of b gives a landing at (b,H−1) facing west. The only changed cell needed by a local test is the possible J mentioned above. Induction on the test tape forces the head to (b+1,H) facing east. No earlier departure in the turn touches the two final-pass cells at b+1, or any column farther east.

The third passage now consumes the E,H pair on each column back to A. This supplies the second eastward arrival of [the eastern proof](east.md), which forces the allowed exit and regenerates the eastern invariant. All intermediate sites stay within the original rectangle. Nothing about the duration of the initial western segment is assumed.

In fact every column from b+1 to A−1 becomes intact at the next release. Its colours on the old H,H+1 rows become I,F. The missing two E cells come from the old depth-2 row and the next sweep. For this **additional** assertion require the old depth-2 row to remain E on these columns up to contact. The first-exit proof above does not require this stronger westward extension.

### Why use a fixed column here?

Word 2 permits large detours below an initially intact strip. For example at n = 24,800 the previous b was −17,873. The columns from −17,869 through 19 were intact at release. Before first reaching A, the walk went 7,392 columns east of the previous b outside the three active rows. This rules out assuming that the first approach to the nearby intact columns always initiates their regular passage. The diagnostic in the replay measures the greatest such eastward offset, with a floor of three. It starts the comparison at −57 for row 400. The more restrictive trial contact six columns east of the previous b already fails at row 1,793.

## Checks and limits

The same timing check applies to both words. Starting the clock at the first visit to the fixed column A, there are n−w+1 uniform columns in the east, two eastern corner turns, A−b−1 intervening western columns to traverse twice and the local turn. With t the length of its tape and c the second corner length in [the table](east.md#the-finite-corner), the time to first exit is exactly

    6(n−w+1) + 10 + c + 4(A−b−1) + t.

[The direct replay](joins.cpp) chooses b by scanning pairs of G,J columns from the east. It retains the 33 by 33 patch around the turn at first contact with A. It checks the entire time identity and the first-exit prediction, including the 65-move climb after the exit. For word 1 it also checks the earlier moving contact. The [second checker](turns.py) recovers first-read requirements from each turn and compares them with these saved patches.

The two runs reproduce the [same 61,202 stages](exits.md#finite-evidence) with new tests. The turn catalogue was extracted from these runs. In particular the word 2 turn at row 6,462 goes seven columns west of b and the 194-move turn at 11,964 occurs just once. A shorter list fitted to early data would miss them. Other colour tests might also work. No exhaustive claim is made about possible safe turns.

Run from a writable copy with several GiB of memory.

```sh
python3 -B east.py
python3 -B edge.py
python3 -B turns.py
c++ -std=c++17 -Wall -Wextra -O3 joins.cpp -o joins
./joins 1 36000 > b1.csv
./joins 2 26000 > b2.csv
python3 -B turns.py b1.csv b2.csv > actual.txt
diff -u turns.txt actual.txt
```

For [the Lean kernel replay](strip.txt) use the [same staged project](README.md#reproduction). Strip only needs Memory.Common. For the [second replay](strip-gaps.txt), first build through Windows as in the sweep instructions.

```sh
lean -j1 -s65536 -o Strip.olean Strip.lean
leanchecker --verbose Strip
lean -j1 -s65536 -o StripGaps.olean StripGaps.lean
leanchecker --verbose StripGaps
```
