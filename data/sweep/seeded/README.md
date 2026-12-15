# One rule, infinitely many highways

15 December 2026 · [Explore a walk](explorer.html) · [Inspect the construction](pump/README.md) · [Check the finite graph](proof/README.md) · [Generate a seed](family.py)

**Theorem.** Let a nonempty left/right word have infinite repetition beginning `LLRLRRLLL`. Start the ant at the origin facing north on an otherwise blank square grid with finitely many cells painted. For every integer n ≥ 0, there are **at least 4ⁿ distinct ordered highways at each of the two least periods**

**168 + 64n** &nbsp; and &nbsp; **216 + 64n.**

The seed may depend on the order. The construction works for `LLRLRRL`, `LLRLRRLL` and `LLRLRRLLL`. The nine-letter condition concerns the turn lookup table in colour order. The head can read those colours in a different order.

The count identifies cyclic shifts in time, translations and rotations of the plane. Time runs forward. The generated walks repeat position up to a nonzero translation, heading and old cell colour from the first move. Their period is minimal even for an eventual translation of position alone. A whole board need not repeat. This result makes no prediction about reaching these paths from a blank board.

This is a mathematical proof with executable checks of finite data. The proof here does not depend on a Lean formalisation. [Gajardo, Lutfalla and Rao, *Ants on the highway*, p. 8](https://arxiv.org/pdf/2409.10124#page=8) singled out the eight-letter case as a candidate for infinitely many highways. Their infinite construction uses `LLRLRL`. The [earlier TurmiteLean family](https://github.com/lcww1/turmite-lean/tree/b778a82591a37b917489a9938c323fc2fde68c0d/studies/eight-trillion/highway) uses `LLRLRRLRL` and has periods 272 + 64k. We make no claim of priority.

## The short proof

**From a path to a seed.** Work initially with the head facing south and translation (−2,+2). Each step crosses between consecutive diagonal levels x + y. Points at the same level and with the same parity of x form a class under the translation. In one period sort departures in a class by increasing x, breaking ties by move number. At a fixed physical point, successive copies of the period encounter precisely this order. A copy numbered r contributes a departure at x from a base departure at x + 2r.

For every class we check that its turn list is a prefix of `LLRLRRLLL`. At a physical point initialise the colour to the number of class departures with base abscissa strictly smaller than that point's x, modulo the length of the rule. It suffices to do this within the class's minimum and maximum abscissas, since points farther right are never used and those farther left see the full list. Thus only finitely many cells need paint. At any departure the colour is the rank in that ordered list modulo the word length, with ranks starting at zero. This verifies the turn and the old colour through every translated copy by induction. The viewer rotates the result by 180° and uses a north-facing start with drift (+2,−2).

**Joining rows.** A row contains all departures at one level in chronological order. Its two boundary lists specify each crossing by the departure x and movement direction. When a path exits a row into a neighbouring row, its next visit must come back from the same side. Across a common boundary the lists match in full, after a horizontal shift along the diagonal. Starting at the top, replace each upward excursion of the row below by the corresponding finite traversal above it. This consumes every listed visit exactly once. At the bottom the last return is the first point of the next period. See [the composition argument](proof/README.md) and [the certificate](graph.json).

**Growing the path.** In a local row, shift every x ≤ −6 by j cells to the left. Leave the other x values and the offsets joining neighbouring rows unchanged. Call this operation Tʲ. For each of 62 moving rows the crossing coordinate and its departure lie on the same side of the cut after allowing for their local origins. Every boundary consequently transforms by that same Tʲ. Its two groups of x values separate without crossing. Within each parity of x, the sorted order is fixed for even j and for odd j separately. Checking j = 0 and 1 therefore covers every j. [The checks](family.py) use the original row data and test both parities.

Take two pairs of boundary lists, A = {57, 63} and B = {60, 76}, using zero-based indices in the graph. Put k ≥ 0. The [piece table](pump/pieces.csv) supplies all the following choices. Each intermediate state can be chosen independently.

| Section | Endpoints | Moves | Choices for specified endpoints |
|---|---|---:|---:|
| Lower end | Bottom to A | 109 or 157 | 2 at either length |
| Outward, k pieces | T^(3i) A to T^(3i+3) A′, i from 0 to k−1 | 32 each | 1 per pair |
| Middle | T^(3k) A to T^(3k) B | 40, 72 or 104 | 2, 5 or 10 |
| Return, 3k pieces | T^(j+1) B to T^j B′, j from 3k−1 down to 0 | 32 each | 1 per pair |
| Upper end | B to top | 147 | 1 |

Each adjacent pair of sections has exactly the required common list. For fixed lengths, the section boundaries are recoverable by row count. Every Tʲ is injective and the shift at each row is known. Undoing it recovers the chosen rows. The two boundary choices at each stage give 2^(k+1) possible A sequences and 2^(3k+1) possible B sequences. Multiply by the two choices at the lower end and the number of middle choices.

| Middle | Shorter prefix | Longer prefix | Orders constructed at each period |
|---:|---:|---:|---:|
| 40 | 296 + 128k | 344 + 128k | 16 × 16ᵏ |
| 72 | 328 + 128k | 376 + 128k | 40 × 16ᵏ |
| 104 | 360 + 128k | 408 + 128k | 80 × 16ᵏ |

**Leastness and uniqueness.** The bottom level is visited three times, at x = 0, 0, 1. Its next visit has x = −2. If a shorter translation occurred eventually, the periodic sequence of unit steps would have a proper divisor of its displayed period as a period. The repetition factor must divide both components of (−2,+2), so only halving is possible. A half translates by (−1,+1), preserving the bottom level, which would force an even number of bottom visits. This contradicts three. Cyclic equality of turn lists would align paths by a rotation, a translation and a change of cut. The common directed displacement fixes the rotation. The successive differences 0, +1, −3 between bottom visits fix the cut. The aligned path determines every ordered row. Different choices therefore yield distinct orders.

At n = 0 the [finite graph](periods.csv) supplies one order at 168 and one at 216. At n = 1 it supplies five each at 232 and 280. For n = 2 + 2k use the 40-move middle. For n = 3 + 2k use the 104-move middle, since 80 ≥ 64. This proves both lower bounds. The 72-move middle gives two additional progressions.

## Where the construction came from

Among the 8,475 verified blank-start records through length 16, 81 orders could be transferred to the seven-letter word. Joining rows of these orders gave 3,568 paths. Allowing new rows between observed crossings raised this to 79,546. Searching for interior crossing lists inside blocks of two and three adjacent rows enlarged the graph.

| Stage | Internal crossing lists | Rows | Paths |
|---|---:|---:|---:|
| Original rows with compatible additions | 366 | 508 | 79,546 |
| Two-row search | 372 | 522 | 97,190 |
| Three-row search and recheck | 528 | 877 | 2,962,074,298 |

The last graph is acyclic. At each vertex, sum the path-count polynomials of the possible successors, multiplying each by z raised to the number of moves on the row. At the top use 1. The bottom gives [120 nonzero coefficients](periods.csv), from period 168 through 1,560. There are 2³⁰ paths at **each** of periods 1,512 and 1,560. Repetition of similar rows with an increasing horizontal gap suggested the unbounded construction. The finite and unbounded families overlap. Their counts must be kept separate.

## Reproduction

From this folder use Python 3.10+ without optimisation. No external package is needed. In the first two commands the graph is independently checked by different implementations. The third checks the movable pieces and seed-size formulas. The last two generate witnesses and replay the full old-colour schedule twice. The family index and finite graph index each start at zero. The [viewer](explorer.html) labels paths from one.

~~~sh
python3 check_graph.py
python3 proof/verify.py graph.json
(cd pump && python3 audit_family.py)
python3 family.py --n 5 --index 855 --word LLRLRRLL --save example.json
python3 family.py --graph --index 2962074297
~~~

Use `--p 1` for the second progression. Use `--extra` for 328 + 128n or, together with `--p 1`, 376 + 128n. The [independent witness generator](pump/witness.py) uses the south-facing pose and a seed minimised for the prescribed bottom cut and ordered turns. The [support formula](pump/README.md) concerns that convention. The north-facing seeds used by `family.py` preserve exact reads and may use more paint.

The [native checks](snapshots.csv) compare 32 separate examples at P−1, P+1 and 3P. Python, pinned TurmiteCore and Golly 5.0 agreed at all 96 endpoints on clock, position, heading and the full nonzero cell field. These comparisons measure local dynamics. Golly endpoint population does not measure the number of sites ever visited. [snapshots.py](snapshots.py) requires a built copy of the Turmite Golly bridge, a new output directory and a new CSV path as its three positional arguments.

The file `explorer.html` runs locally without network access. Rebuild it with `python3 render.py`. To regenerate the discovery graph from the 81 paths, copy the [search directory](search/) to fresh storage and run the following there. The searches take several minutes. Their completeness is unnecessary for the lower bound, which is checked directly against the graph.

~~~sh
c++ -O3 -std=c++17 bridge.cpp -o bridge
python3 graph.py
cmp graph.json ../graph.json
~~~

For the comparison use the released graph as the second file, adjusting its path if needed. Its SHA-256 is `efd5765c7f311c22677182449a40fcc854bac1c8743459a9c72074ea92ad7f41`.
