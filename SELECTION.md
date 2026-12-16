# Which blank starts select the 29-right highway?

[Explore the orders and the plates](https://lcww1.github.io/turmite-highway-atlas/selection.html) · [All 22 certificates](data/family-24/selection/rules.csv) · [Reproduction](#reproduction) · [Sources](SOURCES.md#blank-start-traversal-orders)

**Every one of the four 332-move orders has a blank-start example.** The five-letter rule selects one of them. A search of longer primitive words found 22 certificates spanning all four. The 22 records form a supplementary study, separate from the illustrated census and the earlier 132-walk comparison.

There are two questions here. Which lengths of the literal word $L^{n-2}RL$ enter the construction at their own length? Which other words, using a different number of colours, eventually make exactly the same ordered turns? The second comparison uses the whole cycle up to cyclic phase and reflection. The signed displacements and colour clocks in the certificates always use the original literal words.

## The single-right family

At the recorded block starts, put the head at the origin and rotate its incoming heading to east. The second block uses $(A,B,C)=(n-5-a,n-4-b,n-2-c)$. Either starting point describes the same cycle.

| Length | Physical block start | Three old colours | First counts | Complement | Moves |
|---:|---:|---|---|---|---|
| 5 | 8,817,704,198 | 1, 1, 3 | 0, 1, 0 | 0, 0, 3 | 158 + 174 |
| 65 | 535,619,822 | 1, 4, 60 | 60, 58, 3 | 0, 3, 60 | 2,798 + 2,334 |
| 143 | 12,885,009,212 | 139, 2, 1 | 0, 138, 140 | 138, 1, 1 | 6,238 + 5,134 |
| 283 | 52,119,439,389 | 4, 280, 0 | 275, 0, 281 | 3, 279, 0 | 12,382 + 10,190 |

**Only those four lengths select this family in the blank replay.** The [survey](data/family-24/selection/survey.csv) checks every length from 5 through 689. The other 680 lengths from 7 through 689 have 42 right turns per period and least period $56n-52$. [Length six](rules/06/LLLLRL.md) has period 988. The split equations require $n\ge5$. The [tail theorem](https://github.com/lcww1/turmite-lean/blob/56b2de7639d43bfc49d7fc929bc225a9afd0a76f/docs/single_right_classification.md) proves the ordinary least period from length 690 onward.

The four positive blank entrances have Lean proofs, [at five](data/family-24/blank) and [at the other three lengths](https://github.com/lcww1/turmite-lean/blob/56b2de7639d43bfc49d7fc929bc225a9afd0a76f/TurmiteLean/Highways/SingleRight/Three.lean). The exclusion over the whole finite range here uses independent computation. There is no claim of a complete kernel proof of that exclusion.

## Three cells determine the order

If a block entrance is certified, read the colours $u,v,w$ at local cells $(-3,-2),(-1,-4),(3,-2)$. They are $A+1,B+1,C$. Consequently

$$
(a,b,c)=(n-4-u,\ n-3-v,\ n-2-w).
$$

The original blank colours are zero, so each reading is its cumulative number of departures modulo $n$. At length 65 the [three visit counts](data/family-24/selection/cells.csv) are 131, 134 and 60. Reducing gives 1, 4 and 60, hence the first split (60, 58, 3). A block takes $28(n-2)+8(a+b+c)+66$ moves.

The [Lean selector](data/family-24/selection/Selector.lean) proves this decoding, the change after one block, and the exact equivalence of two physical orders. It also proves optimality among fixed cell readings on the standard seeds. At length six and above, **no two sites** suffice for every split. The three independent counts affect three disjoint groups of cells. Changing one count in a suitable reference seed preserves two arbitrary readings while changing the order. At five, $a=0$ and two sites suffice. One cannot distinguish every order. See the [kernel audit](data/family-24/selection/audit.txt).

These readings determine the traversal given the entrance. They do not decide whether a transient reaches it or whether all the other required cells agree. We have no formula predicting the selected split from the length alone.

## A false cycle at length 56

The [gap scan](data/family-24/selection/prefixes.csv) checks every possible starting right from the first through each survey witness, inclusive. Its four-gap marker is 0, 0, 1, 2. It scores up to 58 consecutive gaps against the construction, inferring the free counts at gaps 10, 14 and 22. The scores in that file refer to the number of **complete gaps**, including the right turn that terminates the last gap.

Of 8,012,837 markers, eight matched all 58 gaps. Seven were starts on the four successful paths, including earlier block phases before the colours stabilised. The eighth occurred at **length 56**. No other length even matched 15 gaps in the tested intervals.

At clock 419,094,913 the head is at (−31, −256) facing west. The three readings 51, 2, 53 predict (1, 51, 1) followed by (50, 1, 53). Both blocks work, taking 2,002 and 2,410 moves. The initial colour discrepancies in the protected region drop from eleven to two, then to one. The single remaining mismatch is at local (−1, −5) in the translated frame, absolute (−32, −253), with colour 4 where 2 is required.

The [literal window](data/family-24/selection/miss56.csv) agrees with the predicted turns for **5,306 moves**. The old colours already differ at offset 9. At clock 419,100,219 the ant reads 54 instead of 52 at that same cell and turns right instead of left. Its eventual highway has period 3,084.

**One-cell experiment.** At the first marker change the old colour at (−32, −253) from 1 to 55. All 4,412 turns of the first cycle are preserved. The entire protected region now agrees at its end. The seeded propagation theorem therefore gives perpetual period 4,412 for this modified state. The alteration is a counterfactual experiment, excluded from the blank results.

## Why longer rules can use the same order

The [formal proof and follow-up study](MULTIPLICITY.md) establish the profile and forced prefix in Lean, test the last effective switch in four walks, and apply the restriction to three larger constructions.

Take a site far ahead of the transient and count all its departures across translated copies of the cycle. In local coordinates classify sites by diagonal $k=y-x$ and parity of $x$. Copies differ by (2, 2), so these labels identify individual site classes. Both parities have the following multiplicities.

| Diagonal | Departures |
|---|---:|
| −6, 6 | $n-2$ |
| −5, 5 | $2n-3$ |
| −4, 2 | $3n-3$ |
| −3, 1 | $4n-5$ |
| −2, 0 | $5n-4$ |
| −1 | $6n-3$ |
| 3 | $2n+2$ |
| 4 | $2n+1$ |

These counts are independent of the split. Each gap has a fixed remainder modulo four. Its complete laps contribute one departure to each of four fixed corners per lap and return to the same pose. The lap counts are affine functions of $n,a,b,c$ after substitution of the complement. Thus every multiplicity is affine too. The [checker](tools/verify_selection.py) evaluates the zero triple at lengths five and six and the three unit triples at six. Those five independent evaluations fix every coefficient. This is a separate finite calculation.

The busiest site therefore forces the first $6n-3$ letters of any carrier word repeated cyclically, up to a whole-word mirror. It is initially blank, and every visit advances its colour by one. In particular, for a word of the same length this fixes the entire word including its phase. At length five the required 27 letters are `LLLRLLLLRLLLLRLLLLRLLLLRLLL`. This is necessary for the eventual walk. The remaining letters can change its approach from blank.

## All four orders from blank

An aligned cycle begins with the reference block (0, 1, c). The following are the earliest path onsets among the new rules in each order. The four example times differ from the block starts used to decode the single-right family above.

| c | Moves | Longer rules | Earliest path onset | Rule |
|---:|---|---:|---:|---|
| 0 | 158 + 174 | 6 | 367,482 | [`LLLRLLLLRLLLLRLLLLRLLLLRLLLRLLRLRLLRRRRRLLLRR`](data/family-24/selection/LLLRLLLLRLLLLRLLLLRLLLLRLLLRLLRLRLLRRRRRLLLRR/plate.png) |
| 1 | 166 + 166 | 3 | 440,977 | [`LLLRLLLLRLLLLRLLLLRLLLLRLLLLRRRRLRLRLLLLLLL`](data/family-24/selection/LLLRLLLLRLLLLRLLLLRLLLLRLLLLRRRRLRLRLLLLLLL/plate.png) |
| 2 | 174 + 158 | 4 | 65,557 | [`LLLRLLLLRLLLLRLLLLRLLLLRLLLLLLRLLRRRRRRLRLRLL`](data/family-24/selection/LLLRLLLLRLLLLRLLLLRLLLLRLLLLLLRLLRRRRRRLRLRLL/plate.png) |
| 3 | 182 + 150 | 9 | 11,786 | [`LLLRLLLLRLLLLRLLLLRLLLLRLLLLLRLLRRLRLLLLRRRLLL`](data/family-24/selection/LLLRLLLLRLLLLRLLLLRLLLLRLLLLLRLLRRLRLLLLRRRLLL/plate.png) |

We also found four words of the **same length 46**, one for each order, with the **same first 29 letters**. Their first 1,614 moves agree. At clock 1,614 all four face north at (−1, −3), reading 29. This is the first time they consult the remaining 17 letters. Their eventual full cycles never read above colour 26.

| c | Shared prefix followed by this suffix | Path onset |
|---:|---|---:|
| 0 | [`LLLRLLLLLRLLRLLRR`](data/family-24/selection/LLLRLLLLRLLLLRLLLLRLLLLRLLLLLLLLRLLLLLRLLRLLRR/trace.csv) | 480,287 |
| 1 | [`LRLRRRLRLRLRRLLLL`](data/family-24/selection/LLLRLLLLRLLLLRLLLLRLLLLRLLLLLLRLRRRLRLRLRRLLLL/trace.csv) | 569,759 |
| 2 | [`LLLLRLLLLRLRLRLLR`](data/family-24/selection/LLLRLLLLRLLLLRLLLLRLLLLRLLLLLLLLLRLLLLRLRLRLLR/trace.csv) | 756,334 |
| 3 | [`RLLRRLRLLLLRRRLLL`](data/family-24/selection/LLLRLLLLRLLLLRLLLLRLLLLRLLLLLRLLRRLRLLLLRRRLLL/trace.csv) | 11,786 |

The shared prefix is `LLLRLLLLRLLLLRLLLLRLLLLRLLLLL`. These words demonstrate how the initial trajectory can choose the final order even when the entire rule prefix used in steady motion is held fixed.

The screen covers all **1,048,573 primitive candidates** of lengths 6–46 in this orientation satisfying the 27-letter constraint. It tests aligned starts at clocks 0 through 999,999, following the last one for its full 332 steps. It does not exhaust later onsets. A 64-turn filter retained 158 words. Of the 24 matching a complete turn cycle, 22 passed the full forward-ray and least-period tests. The two transient examples matched 495 and 410 turns respectively. The selected rules are primitive, so repeated spellings of `LLLRL` contribute no extra cases.

Each proof compares the initial tape with the translated tape after a period on every forward ray through a departure. Beyond the rectangular bound both tapes are blank. The direction cycle excludes smaller lags. Reversing from the witness gives the last failed position, heading and colour comparisons. A second, literal forward walk checks each recorded onset window. These longer-rule results are computational certificates. They establish the same cyclic turn orders, without identifying the higher-colour rules with the literal five-letter rule.

## Reproduction

From the atlas root run Python 3 with assertions enabled. The second command compiles the C++ and C walkers and replays the longer rules, both transient candidates and the length-56 control.

```sh
python3 -B tools/verify_selection.py
python3 -B tools/verify_selection.py --blank
```

For a full rescan, set `atlas` to the absolute atlas path and run the following from an empty scratch directory. Use C++17 and adjust the two worker counts as needed. The single-right walker skips complete four-left laps using the distance to the next right at each corner. Only the stopping counts are supplied, with a physical lower bound at length six. The screen uses literal turns. It tries one orientation because exchanging all L and R reflects the walk.

```sh
set -eu
src="$atlas/data/family-24/selection"
c++ -std=c++17 -O3 "$src/scan.cpp" -o scan
c++ -std=c++17 -O3 "$src/trail.cpp" -o trail
c++ -std=c++17 -O3 "$src/suffix.cpp" -o suffix
python3 -B "$src/run.py" survey ./scan "$atlas/data/single-right/extended/entrances.csv" 8
python3 -B "$src/search.py" ./suffix "$atlas/data/family-24/splits.csv" screen 1000000 46 8
python3 -B "$atlas/tools/verify_selection.py" --survey survey --screen screen
./trail 5 1761316185 1761316214 > trail5.txt
./trail 56 7367978 7367978 > trail56.txt
./trail 65 8122278 8122307 > trail65.txt
./trail 143 89462914 89462943 > trail143.txt
./trail 283 183138764 183138764 > trail283.txt
python3 -B "$atlas/tools/verify_selection.py" --trails .
```

The [screen summary](data/family-24/selection/screen.csv) contains per-length hashes of the full run. The [candidate list](data/family-24/selection/candidates.csv) contains all 64-turn matches. Trail coordinates use the rotated frame. Retain the counts on the thirteen forward diagonals inside `Second.zone` to obtain the [cell readings](data/family-24/selection/cells.csv).

For Lean 4.34.1 use the [same pinned scratch checkout as the general proofs](FAMILY24.md#reproduction). From that checkout run

```sh
cp "$atlas/data/family-24/Orders.lean" TurmiteLean/
cp "$atlas/data/family-24/selection/Selector.lean" TurmiteLean/
cp "$atlas/data/family-24/selection/AuditSelector.lean" .
lake build TurmiteLean.Selector
lake env lean AuditSelector.lean
lake env leanchecker --verbose TurmiteLean.Orders TurmiteLean.Selector
```
