# Word 1 · Four states at the western edge

[Moving edge](edge.md) · [Strip](east.md) · [Finite proof](stair.py) · [Results](stair.txt)

**One can replace the required colours at contact by counts of entrances to a 34-cell patch.** The initial patch is computed from blank. Its future colours follow from the counts and a last-entrance test. On odd rows there are two possible transitions. The next even row has a unique transition in either case. The test on the western walk is still open.

## Patch at release

Keep the release conditions and normalised coordinates of [the moving-edge argument](edge.md). Take coordinates relative to (X,H), with H = n−6. For example (−4,0) means (X−4,H). At each column below, include every site from the lower limit through relative height 4.

| Relative column | −8 | −7 | −6 | −5 | −4 | −3 | −2 | −1 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| Lower limit | 4 | 3 | 2 | 1 | 0 | −1 | −1 | −2 |

At release the 26 sites at positive heights are E. The other eight have one of four patterns. Each column is read **downwards** from relative height 0.

| State | n | q | −4 | −3 | −2 | −1 |
|---|---|---:|---|---|---|---|
| A | odd | 1 | F | FI | FG | FGK |
| B | even | 1 | F | FJ | FH | FGK |
| C | even | 0 | F | FI | EK | EKN |
| D | odd | 1 | E | EG | EF | FGL |

At n = 400, X = −187 the state is **B**. This assertion and the [initial intact strip](edge.py) are finite checks from blank. Recall that q = (n−X) mod 2. For q = 1 the extra K at (0,−2) belongs to the existing edge invariant.

## Test on the western walk

Take the first exit after release from [−n−1,X−1] × [−n,n−2] in absolute coordinates. This is finite by [the no-trap result](exits.md). Until this exit, record every step into the patch from outside it. An entrance records its landing site and heading in relative coordinates.

| Input | a | b | c | d | e |
|---|---|---|---|---|---|
| Site | (−4,0) | (−5,1) | (−3,−1) | (−2,−1) | (−4,0) |
| Heading | east | east | east | north | north |

Require that the western exit goes **directly from the patch into column X**, and that all patch entrances are listed above and have the multiplicities in one row below for the current state. When d occurs require that the last input is d. No particular height on reaching X, no colours there and no clock are prescribed. Any order obeying this test suffices.

| From | a | b | c | d | e | Turn | To | Local orders | Observed input | Occurrences |
|---|---:|---:|---:|---:|---:|---|---|---:|---|---:|
| A | 2 | 1 | 2 | 4 | 0 | M | B | 256 | abaccdddd | 11,746 |
| A | 0 | 0 | 1 | 0 | 0 | L | C | 1 | c | 6 |
| B | 2 | 1 | 1 | 3 | 0 | M | A | 60 | abacddd | 11,753 |
| C | 0 | 0 | 0 | 0 | 1 | S | D | 1 | e | 6,048 |
| D | 1 | 0 | 2 | 0 | 0 | L | C | 2 | acc | 6,042 |
| D | 3 | 1 | 3 | 4 | 0 | M | B | 1,150 | acabaccdddd | 6 |

Equivalently, stop the exterior walk on its first attempted exit from the box or entry into the patch. An exit is forbidden. For each entry process the patch until leaving it. If it sends the head back west or down into the box, repeat with all writes retained. Stop successfully only on a patch output into column X. The counts include the final entry. “Local orders” counts permutations consistent with such a first exit in the patch calculation. The exterior may rule out many of them.

## Why the test suffices

1. The head at release is west of the patch. Between inputs no patch cell can change. Therefore an input sequence determines every departure inside the patch and the successive outputs, regardless of what happens between the outputs and the next inputs.
2. [The finite check](stair.py) enumerates the permutations, starting each input at its specified pose and applying the literal word until the first landing outside the patch. An early exit into column X or above height 4 is incompatible with the test. A completed sequence must send its final output into X. In all 1,470 remaining cases the output is east at relative height q−1. Every retained prefix is checked with all earlier writes. A guard failure raises an error, including on discarded orders.
3. The intact strip now forces the first outward passage and the eastern turn. On reaching the western end of the return, the head is at (−q,−1) facing west. Column 0 has EGJ in order 1,0,−1 when q = 0. When q = 1 the return has already crossed it, so it has EHK and K immediately below. Using those cells and the calculated patch alone, the checker executes 6, 14 or 30 moves for S, M or L and verifies the endpoint (1−q,0) east. For q = 1 it also checks the final two moves through column 0. The eastern proof supplies the rest, excluding all forbidden first exits.
4. Write m = 1 for M and 0 otherwise. The last columns in the patch and the old edge regenerate the intact strip from X−m, with a non-I on old height 0 in the column immediately to its west. The K below the new edge is supplied whenever required. The new patch site (u,v) comes from old (u−m,v+1). For v < 4 this site belongs to the old patch by the staircase of lower limits. The checker compares every such colour after all writes. The new sweep supplies the E row at v = 4 by the [third-row argument](gates.md). This is in the interior because X−(−n) starts at 213 and never decreases, while X remains negative. Hence every required colour in the new state is accounted for.

After the initial B → A, grouping successive odd and even rows gives only **MM** or **LS**. Each MM shifts X two columns west and each LS leaves X fixed. No further condition on the sequence of these choices is needed for the implication to [unbounded record gaps and zero velocity](turns.md). This does not establish that the western approach always obeys the test.

## Reproduction

The input sequences in the table come from 35,601 blank transitions through row 36,000. They informed the test. The predicted next state is A at X = −23,692. The last replay ends at the next north record before that release. No all-time conclusion follows from the observed sequences.

Run the finite proof with Python beside [handoff.py](handoff.py). To score the long blank replay, [instrument](stair_replay.py) the existing [joins.cpp](joins.cpp) in a writable copy.

```sh
python3 -B stair.py
python3 -B stair_replay.py > recorded.cpp
c++ -std=c++17 -O3 recorded.cpp -o recorded
./recorded 1 36000 > stair.csv
python3 -B stair.py stair.csv > actual.txt
diff -u stair.txt actual.txt
```
