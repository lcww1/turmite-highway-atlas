# What fixes a traversal order?

[Explore the counts and plates](https://lcww1.github.io/turmite-highway-atlas/multiplicity.html) · [Lean proof](data/family-24/multiplicity/Multiplicity.lean) · [Five certificates](data/family-24/multiplicity/rules.csv) · [Search table](data/family-24/multiplicity/survey.csv) · [Sources](SOURCES.md#departure-counts-and-larger-orders)

A cell on the busiest diagonal of the 29-right highway receives exactly $6n-3$ departures. This gives a necessary opening for another rule to produce the same traversal. We used it to find **five further orders from blank**, including alternatives for all three larger exceptional lengths. A separate intervention on four length-46 walks identifies the last instant at which changing a suffix can change the eventual order.

The [follow-up proof](REALISATION.md) verifies all five blank entrances, orders and least periods in Lean. The account below describes the original discovery and computational verification.

## A formula for every diagonal

Here $n$ is the length of the reference word $L^{n-2}RL$, with $n\ge5$. A different rule may have a different length. The reference block starts at the origin facing east. Each block moves by $(1,1)$ and the period of two blocks moves by $(2,2)$. The [split construction](FAMILY24.md) allows free counts $(a,b,c)$ in the first block and counts $(n-5-a,n-4-b,n-2-c)$ in the second.

In the infinite reference walk, every cell sufficiently far ahead has the following total number of departures. Both parities of $x$ give the same result.

| Diagonal $k=y-x$ | Departures per cell | At 5 | At 65 | At 143 | At 283 |
|---|---:|---:|---:|---:|---:|
| −6, 6 | $n-2$ | 3 | 63 | 141 | 281 |
| −5, 5 | $2n-3$ | 7 | 127 | 283 | 563 |
| −4, 2 | $3n-3$ | 12 | 192 | 426 | 846 |
| −3, 1 | $4n-5$ | 15 | 255 | 567 | 1,127 |
| −2, 0 | $5n-4$ | 21 | 321 | 711 | 1,411 |
| **−1** | **$6n-3$** | **27** | **387** | **855** | **1,695** |
| 3 | $2n+2$ | 12 | 132 | 288 | 568 |
| 4 | $2n+1$ | 11 | 131 | 287 | 567 |
| All others | 0 | 0 | 0 | 0 | 0 |

### What Lean verifies

- `same_site` identifies a site up to whole periods by its diagonal and horizontal parity. `physical_visits` counts the actual pre-move positions in the original walker.
- `plan_eq` and `evaluate` decompose the 29 right-turn gaps into fixed moves and repeated four-left squares. A lap returns to its starting pose. Its contribution is linear in the number of laps.
- `checked_rows` verifies the coefficients for both parities of all thirteen diagonals using kernel reduction. Each variable has the same coefficient as its complement in the other block. Adding the blocks removes the dependence on the split. `profile_eq` also covers cells outside the strip.
- `accounting` slides a window of one period along the path. A departure in the target cell’s translation class at or behind that cell contributes one future visit. As the window shifts by a move, exactly one such contribution is spent if the ant departs from the target. After the window passes the cell, the total has stabilised. `eventual` gives the exact count and `busiest_site` proves the maximum and its unique diagonal.
- `forced_prefix` concerns another literal word starting from blank. Suppose that from some time its positions agree with the reference under an injective placement of cells and its turns agree under a fixed map, in particular identity or reflection. A sufficiently distant site was untouched during the finite prelude. On visit $j$ its old colour is $j$ modulo the word length, starting with zero. Therefore the first $6n-3$ letters of the two **cyclically repeated** words agree up to that turn map.

The last theorem assumes an aligned infinite traversal. Matching the drawing alone gives no such guarantee. It proves a necessary condition for the walk, and leaves the entrance problem open. The [audit](data/family-24/multiplicity/audit.txt) lists only standard Lean axioms. All three atlas modules passed kernel replay. The interventions and search results below use computational certificates.

## The last effective suffix change

The [four original walks](SELECTION.md#all-four-orders-from-blank) use 46-letter words with the same first 29 letters. They first inspect colour 29 at clock 1,614. Keep the whole tape, head position and heading, and replace the last 17 rule letters once and permanently. The word length stays at 46. Clock $t$ counts completed moves, so a replacement at $t$ acts before departure $t$.

| Original order | Last suffix read $t$ | Read at cell | Original path onset | Changed order at $t$ | Certified at |
|---|---:|---|---:|---|---:|
| 158 + 174 | 480,252 | 30 at (58, −30) | 480,287 | 182 + 150 | 500,494 |
| 166 + 166 | 569,747 | 29 at (56, −53) | 569,759 | 158 + 174 | 2,757,536 |
| 174 + 158 | 756,328 | 30 at (−12, 46) | 756,334 | 166 + 166 | 934,521 |
| 182 + 150 | 11,384 | 32 at (−2, −8) | 11,786 | 158 + 174 | 12,465 |

At $t$ the [recorded replacement](data/family-24/multiplicity/switches.csv) reverses that turn and produces a different order. Each new infinite continuation passes the forward-ray test. The certified clock is a witness and can be later than onset.

**At $t+1$ every one of the 131,072 possible suffixes preserves every subsequent move.** The original walk never again reads a colour above 28. This follows from the literal replay to the certified period and the recurring maximum of 26 thereafter. All replacements keep the same colour update, so induction gives the identical future tape and path. This is an exact last opportunity for this intervention. It does not imply that every earlier switch changes the order. It says nothing about changes to the tape or the first 29 letters.

The gap from $t$ to original path onset is 35, 12, 6 or 402 moves. Allowing changes from colour 27 instead would pose a different question. The last reads of colours 27 or higher are at 480,337, 569,915, 756,498 and 11,550 respectively. A path can repeat while the observed colours are still settling.

We screened the 65,536 suffixes reversing that last turn per walk, seeking the first aligned full cycle in the next 450,000 start times. For 166 + 166 we extended the unmatched trials through 3,500,000 start times. This generated candidates only. For the third row the first full turn match preceded the certified witness by 332 moves. These are two-rule experiments and do not count as additional fixed-rule blank starts.

## Five alternative orders with fixed rules

Each row uses one primitive rule continuously from the blank grid. The parameters refer to the first detected full pair of blocks. The first match can begin before the colours settle. The comparison of the order is cyclic, with the same orientation convention as the atlas.

| Reference $n$ | Rule length and plate | Counts | Complement | Block moves | Path onset | Full-event onset |
|---:|---:|---|---|---|---:|---:|
| 65 | [389](data/family-24/multiplicity/65-67/plate.png) | 55, 3, 61 | 5, 58, 2 | 2,782 + 2,350 | 111,280,336 | 111,282,418 |
| 143 | [860](data/family-24/multiplicity/143-186/plate.png) | 1, 136, 0 | 137, 3, 141 | 5,110 + 6,262 | 223,132,984 | 223,132,986 |
| 143 | [861](data/family-24/multiplicity/143-206/plate.png) | 1, 0, 0 | 137, 139, 141 | 4,022 + 7,350 | 8,629,231,770 | 8,629,232,879 |
| 143 | [863](data/family-24/multiplicity/143-613/plate.png) | 138, 1, 0 | 0, 138, 141 | 5,126 + 6,246 | 6,633,944,195 | 6,633,951,544 |
| 283 | [1,644](data/family-24/multiplicity/283-230/plate.png) | 0, 1, 3 | 278, 278, 278 | 7,966 + 14,606 | 40,076,643,769 | 40,076,653,934 |

The 1,644-letter word is $(L^{281}RL)^5 L^{229}$. It wraps to its first 51 letters to provide the 1,695 required turns. This example shows why the theorem is about cyclic words. All five have a known drawing and previously unrecorded traversal identifiers in the [atlas comparison](SOURCES.md#departure-counts-and-larger-orders). These supplementary results leave the original census unchanged.

### Search limits

We enumerated all primitive words through the listed lengths in one orientation that satisfy the necessary prefix at that $n$. Complementing all letters mirrors the path. We first allowed four letters beyond the forced prefix. At 143 the first 171 trials yielded only the control, so we extended that search to nine extra letters. The unequal limits make the three hit rates unsuitable for a direct frequency comparison.

| $n$ | Longest word | Candidates | Last starting right tested | Original | New orders | Other proved periods | Unresolved |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 65 | 391 | 93 | 8,122,307 | 1 | 1 | 15 | 76 |
| 143 | 864 | 1,163 | 89,462,943 | 1 | 3 | 577 | 582 |
| 283 | 1,699 | 311 | 183,138,764 | 1 | 1 | 224 | 85 |

The right index is zero-based. We used the original reference entrance index at each length and included 58 more gaps to score the final start. A run could stop early with a proof. The final scan left no boundary stops. Across 99,143,068,773 possible starting rights, 7,182,971 matched the four-gap marker. We checked all 58 gaps of the two blocks, inferring $a,b,c$ at gaps 10, 14 and 22. An 864-letter word matched 43 gaps before eventually reaching period 7,956.

The [survey](data/family-24/multiplicity/survey.csv) records the stopping pose, clock, best prefix and first occurrence. Use the zero-based index within each length family to recover the word from [the enumerator](data/family-24/multiplicity/carriers.py). A positive period means the scanner found an exact translated tape match on every forward ray of the cycle and a primitive direction sequence. Its periodicity test uses recent gaps to propose a period. A zero means that test supplied no proof at the stop. The original controls retain their [previous proofs](data/single-right/exceptions/certificates.csv). Among the remaining cases, 816 have least period $56n-52$ and 743 are unresolved. Later entrances and longer words remain possible.

The [five records](data/family-24/multiplicity/rules.csv) include literal rules, signed drift, onset clocks and checksums. For each, a separate C++ walk from blank checks forward rays and reverses to find the last failed position, heading and read comparisons. A C implementation independently writes the physical window through four full periods. The verifier compares the entire window and checks the cyclic match against the two predicted blocks.

## Reproduction

From the atlas root use Python 3 with assertions enabled. The default verifier replays the four interventions and checks the archived survey, identities, traces and windows. The second command also rebuilds the two literal walkers and replays the five new rules, the longest for over 40 billion physical steps.

```sh
python3 -B tools/verify_multiplicity.py
python3 -B tools/verify_multiplicity.py --blank
```

For the search, set `atlas` to the absolute atlas path and work in an empty scratch directory. The worker count is adjustable. The switch search prints candidate clocks. Its chosen replacements are verified separately by the default verifier.

```sh
set -eu
src="$atlas/data/family-24/multiplicity"
c++ -std=c++17 -O3 "$src/study.cpp" -o study
python3 -B "$src/carriers.py" ./study survey 8
python3 -B "$atlas/tools/verify_multiplicity.py" --survey survey
c++ -std=c++17 -O3 "$src/switch.cpp" -o switches
python3 -B "$src/switch_search.py" ./switches candidates 8
```

For Lean 4.34.1, use the [pinned scratch project](FAMILY24.md#reproduction). From that project run

```sh
src="$atlas/data/family-24"
cp "$src/Orders.lean" "$src/Geometry.lean" "$src/multiplicity/Multiplicity.lean" TurmiteLean/
cp "$src/multiplicity/AuditMultiplicity.lean" .
lake build TurmiteLean.Multiplicity
lake env lean AuditMultiplicity.lean
lake env leanchecker --verbose TurmiteLean.Orders TurmiteLean.Geometry TurmiteLean.Multiplicity
```
