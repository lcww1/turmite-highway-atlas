# Exponentially many ordered highways from a seven-letter word

Independent construction audit · 15 December 2026

**The statement checked here.** For every integer n ≥ 0, each of the least positional periods **168 + 64n** and **216 + 64n** occurs in at least **4ⁿ** distinct ordered highways of `LLRLRRL`. Each starts immediately on a finite colouring of the zero background. The proof works for every nonempty word whose infinite repetition begins `LLRLRRLLL`. In particular it applies to `LLRLRRLL` and `LLRLRRLLL`. The least periods also hold against eventual translations. Distinctness is up to a translation, a rotation of the plane and a cyclic shift of time, keeping time forward.

This is a mathematical proof with executable finite checks. It does not count the outcomes of random seeds. It gives no additional blank-start trajectories.

## Inputs and checks

The starting material for this audit is [graph.json](graph.json), SHA-256 `efd5765c7f311c22677182449a40fcc854bac1c8743459a9c72074ea92ad7f41`, and the proposed split at local x ≤ −6 with the two endpoint pairs. [templates.py](templates.py) independently enumerates paths of the specified costs in file order. It does not read a preselected list. [pieces.csv](pieces.csv) gives all 86 results, using zero-based edge numbers. [audit_family.py](audit_family.py) checks the algebraic conditions on all 62 distinct moving edges and the choice counts. [verify.py](verify.py) checks the finite graph, including all boundary lists and cyclic normalisation. These are finite algorithms and arithmetic arguments, without a dependence on a theorem prover.

Use ordinary Python 3.10 or later with assertions enabled. The commands work in this folder. The optional argument to `audit_family.py` names an existing writable directory for regenerating `pieces.csv`.

```sh
python3 verify.py graph.json
python3 audit_family.py
python3 witness.py 2 157 104 20479
```

The last command prints [this example](example.json) as JSON. Its arguments are k, prefix length, middle length and a zero-based choice rank. The seed gives [east, north, old colour] triples. The pose [0,0,2] faces south. The CLI generates one witness without enumerating earlier ones. It verifies two complete periods. The [full check log](check.log) includes all 272 choices for k = 0 and all 4,352 for k = 1 across the six constructions, plus endpoint and interior samples for k = 2 and 9. The argument for all k follows below.

## A row and its two boundaries

At each departure, read the old label, turn one quarter as prescribed, increment the label modulo the word length and take one unit step. Headings 0, 1, 2, 3 mean north, east, south, west. Write h = x+y. Every move crosses a boundary between consecutive heights. Use displacement D = (−2,2). The representative starts at (0,0) facing south. A rigid half-turn gives the equivalent north-facing version with the opposite drift.

An internal graph vertex is a chronological list of boundary crossings with direction and departure x, normalised by the first crossing's x. They alternate up and down. Vertices 0 and −1 are the bottom and top sentinels. An edge supplies one row between the two boundaries, its ordered [x,incoming,outgoing] events and an offset d from lower to upper horizontal origin. Recreate the incoming crossing from the previous site at x−X[incoming], where X is the horizontal part of a unit direction. The outgoing crossing starts at x. Subtract d when expressing either value on the upper boundary. The resulting chronological lists must equal both boundary words, with headings intact.

The checker requires that a departure upward is followed locally by an arrival from above, and similarly downward. The bottom begins with the specified starting pose and ends on the arrival at (−2,2), south. The uppermost row has no higher excursions. Inductively substitute the next entire upper excursion at each ascending exit of a row. The two ordered lists make its arrival and return exact and use every excursion once. This supplies all excursions expected by the next lower row. At the bottom one obtains a single complete trajectory, with every listed event consumed once. Changes to a row can alter the time spent elsewhere, without changing the order of visits in another row.

For fixed h and x parity, a physical site of abscissa x receives an event at generating abscissa u in copy (u−x)/2 whenever this is a nonnegative integer. The full local history is ordered by increasing u with chronological ties. A finite site gets a suffix of that history. The checker requires every full history to be an opening of `LLRLRRLLL`. If a suffix starting at rank r equals an opening of the same length, leave the site blank. Otherwise paint it with r. Ranks 7 and 8 can never be forced, since the final two letters are LL. All forced ranks are therefore valid labels for the shortest compatible word of length seven. Only the finite interval between generating extremes can require paint. These independent local choices realise each proposed turn by induction, establishing the infinite translation. For any fixed starting phase the number of forced sites gives a matching lower bound on the support.

## The variable pieces

Let T reduce each **local** x ≤ −6 by one, leaving larger x, headings, row order and anchor offsets unchanged. Write A for either vertex 57 or 63, B for either vertex 60 or 76. Choices of primed endpoints are independent. T³A consists of vertices 85 and 119 respectively. TB consists of vertices 96 and 92 respectively.

| Piece | Base endpoints | Moves | Rows | Choices for each pair |
|---|---|---:|---:|---:|
| Prefix | bottom to A | 109 or 157 | 8 or 12 | 2 |
| First repeated piece | A to T³A′ | 32 | 2 | 1 |
| Middle | A to B | 40, 72 or 104 | 3, 5 or 7 | 2, 5 or 10 |
| Second repeated piece | TB to B′ | 32 | 2 | 1 |
| Suffix | B to top | 147 | 12 | 1 |

The moving pieces are both repeated pieces and each middle. For every event in each moving piece, the checker verifies that the row x and **both reconstructed boundary abscissas** are on the same side of the split. Therefore computing either crossing commutes with Tʲ for every j ≥ 0. In particular the boundary origin 0 is fixed. Coordinates with x ≤ −6 stay on that side forever. The operation is injective, preserves all x orderings and ties, and powers compose by adding their exponents.

The parity classes can change. For j = 2m + e with e zero or one, each class and its internal ordering depend only on e. Both choices of e are checked for every moving edge, including every chronological tie and both x parities. This handles all j. Changing the origin of an entire row can just permute the names of the two parity classes. A fixed prefix already attains class size nine.

Choose one prefix and one middle length. For k ≥ 0 make the following chain.

1. Start with a prefix ending at A.
2. For i = 0 through k−1 use the first repeated piece transformed by T^(3i). Its output is T^(3i+3)A′.
3. Apply T^(3k) to the middle, ending at T^(3k)B.
4. For j = 3k−1 down through 0 use the second repeated piece transformed by Tʲ. It goes from T^(j+1)B to TʲB′.
5. Follow the fixed suffix.

Adjacent boundary words coincide exactly. This proof operates on transformed lists, even when the resulting signature has no vertex in the original finite graph. An acyclic finite starting graph therefore presents no obstacle.

## Periods, counts and uniqueness

Let p = 0 or 1 select prefix length 109 + 48p. Let M denote the middle length, r its row count and b its choices per endpoint pair. The chain has 20 + 4p + r + 8k rows. Its length is **256 + 48p + M + 128k**. Its choices multiply as

**4 × 2ᵏ × 2b × 2³ᵏ = 8b × 16ᵏ**.

There are four ways to pick the initial A and prefix, two next endpoints at each repeated step, two B endpoints with b internal choices at the middle and a determined suffix.

| M | Periods for the two prefixes | Distinct orders realised per period |
|---:|---|---:|
| 40 | 296 + 128k and 344 + 128k | 16 × 16ᵏ |
| 72 | 328 + 128k and 376 + 128k | 40 × 16ᵏ |
| 104 | 360 + 128k and 408 + 128k | 80 × 16ᵏ |

At the bottom there are exactly three departures with x = 0, 0, 1 followed in the next copy by x = −2. A shorter eventual translational period would make the cyclic heading list repeat an integer number of times. This integer must divide both displacement components, so the sole possibility is a half-period. That displacement would preserve h and pair all bottom visits, contradicting three. Thus the asserted periods are least.

A rigid rotation that carries two aligned cycles of drift D to one another must fix D. It is the identity. The bottom is the minimum level, so a cyclic match sends its visits to bottom visits. Their cyclic increments 0, +1, −3 are all different, uniquely locating the cut. The resulting ordered path determines every normalised crossing list and every local event. At a fixed period the table determines k, p and M. Row counts then determine **every piece boundary and shift exponent**. The inverse of each injective Tʲ on its image recovers the original pieces. All original internal lists are distinct, there are no parallel graph edges and the selected pieces are pairwise different for each endpoint pair. No two parameter choices can coincide as cyclic paths. This does not assert distinct unweighted edge drawings.

For the two stated series, n = 0 uses periods 168 and 216 with one order each. At n = 1, periods 232 and 280 each have five in the fixed graph. For n = 2 + 2k the M = 40 row supplies 4ⁿ. For n = 3 + 2k the M = 104 row supplies 80 × 16ᵏ, more than 4ⁿ. The middle row M = 72 gives a further pair of series. Counts here may overlap the finite graph. Do not add them to finite graph counts at the same period.

## Exact minimum at the prescribed bottom cut

For two consecutive generating x values in a parity class, a forced suffix contributes half their difference in painted sites. For exponent j = 2m + e, the difference increases by 2m if only the earlier event lies on the moving side, otherwise by zero. The checker therefore calculates the exact intercept and coefficient from the two parity cases. Every moving piece of q rows has support c + qj at exponent j.

The prefix contributes 33 + 10p and the suffix 57. The repeated pieces contribute 22 + 2j and 21 + 2j respectively. The middle contributes c + rj, where c = 30 for M = 40, 52 or 53 for M = 72, and 77 or 84 for M = 104. The value for each choice appears in [pieces.csv](pieces.csv). Substituting 3i, 3k and the descending j and summing gives exactly

**12k² + (79 + 3r)k + 90 + c + 10p**.

This is the minimum number of nonzero cells for the fixed ordered path, bottom phase, specified starting pose and no transient. A different phase may cost less.

## Related work

Gajardo, Lutfalla and Rao's [*Ants on the highway*, p. 8](https://arxiv.org/pdf/2409.10124#page=8) includes `LLRLRRLL` among conjectural infinite cases. Their own infinite construction concerns `LLRLRL`. The earlier [Lean construction](https://github.com/lcww1/turmite-lean/tree/b778a82591a37b917489a9938c323fc2fde68c0d/studies/eight-trillion/highway) uses a different opening, `LLRLRRLRL`, for periods 272 + 64k. This audit checks the seven-letter construction directly and makes no priority claim.

