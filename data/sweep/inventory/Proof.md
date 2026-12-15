# Which words can follow a given route?

[Results](README.md) · [Interactive paths](out/explorer.html) · [Reproduction](Reproduce.md)

## Convention and scope

A word w of length n acts on a square lattice. The head reads the colour c under it, turns according to the zero-based letter w[c], increments c modulo n and moves one cell in its new direction. Colour 0 fills all but finitely many sites. Coordinates increase east and north. Headings 0 through 3 mean north, east, south and west. Clock t is the pose just before departure t.

Fix one ordered path of period P, with nonzero drift D and the same incoming heading after P steps. Include its cyclic turn list and all future translates. A witness must follow that path from move zero, starting at a cyclic cut j of our choice. We translate the cut to (0,0) and rotate its incoming heading to north by an orientation-preserving quarter-turn multiple. No reflection, reversal of time, transient, reset or further edit is allowed. We minimise the number of nonzero sites, including a colour under the starting head. Every site in the unbounded plane can be chosen, independently, in the word's full palette.

A route is the cyclic ordered turn word at its least positional period. A translation or rigid rotation of the entire setup keeps this word. The orientation of the drift on the page is immaterial. Two paths on the same edge set can be different routes. An optional stricter problem fixes the numerical old labels and hence also the written labels for the same word.

## The site-history test

For a period list, write zᵢ for the site at departure i, for 0 ≤ i < P. Partition the departures by equality of z modulo D, meaning difference by an **integer multiple of the full vector D**. Within each class choose an origin a and write zᵢ = a + qᵢD.

1. Sort the departures in each class by **i − qᵢP**. There are no ties. At site a + tD the copy of event i is due at i + (t−qᵢ)P. Only events with qᵢ ≤ t can occur at nonnegative times, so the visit list there is a suffix of the sorted class list.
2. Every sufficiently large t admits the full list. In each class infinitely many such physical sites start blank for any finite seed. If the route works for a word w, the N turns in a size-N class must therefore be the first N letters of w repeated forever. Compare all classes, including every largest class. Incompatible prefixes rule out the path.
3. Conversely, suppose every class has the prescribed prefix. A site with the suffix starting at zero-based rank r can be given colour r modulo n. It then makes the prescribed turns. Far enough forward r = 0, far enough back there is no visit, and each class has only finitely many intermediate sites. The resulting support is finite. Induction on each actual departure gives the proposed walk.

**Transfer theorem.** For a known route that works for w, put K equal to its largest class size. A nonempty literal word v supports the same ordered path from a finite seed exactly when the first K letters of the infinite repetitions of v and w coincide. Arbitrarily long but finite approaches cannot evade the necessity argument once the trajectory enters this tail. The construction gives an immediate start.

This criterion fixes the ambient phase, the first letter seen on a fresh cell. A different uniform background colour amounts to rotating the literal rule and applying the test again. Cyclically cutting the trajectory does not rotate the rule. Reflecting the plane complements every turn. All Atlas representatives considered here begin with L, so a mirrored route requires an R-first word. Including both global orientations merely complements the qualifying prefixes. No L-first word can acquire extra routes by reflection. Counts use a single fixed background per word, without aggregating separate background phases. A cyclic shift of a rule is eligible only if its own repetition passes the test.

## Exact minimum

For the class of N events let s be its full chronological word. At a chosen cut the required local list is s[r…N). An unpainted cell can produce this list precisely when it equals s[0…N−r). If these strings differ, the site must have a nonzero initial label. Rank r modulo n always supplies a valid label. A site at which the strings agree can start at zero. These separate decisions attain the sum of the per-site lower bounds. This proves the exact minimum for that cut, simultaneously for every compatible word. The painted **sites** can stay fixed across words. In general the numerical labels may have to change.

To fix a numerical read sequence for the original word, the first old colour itself must match, so every visited site with r nonzero modulo n must be painted. At unvisited sites use zero. These are separate optima.

At cut j, replace qᵢ by qᵢ + [i < j]. In the cyclic list starting at j the time keys all decrease by j, so the order and full class words stay fixed. For adjacent ranks with effective coordinates q(prev) ≥ q(now), exactly q(prev)−q(now) physical sites start at the later rank. This counts even those sites absent from the first period. Advancing by one departure removes just the first letter from that physical site's remaining word. Checking the P cuts gives a global minimum in the scope stated above. The full numerical and turn optima may use different cuts.

[rank.cpp](rank.cpp) implements the sorted classes. [audit.cpp](audit.cpp) starts from the independently generated blank board B at the full onset T, counts multiplicities M in the next period and checks B(z) = B(z+D) + M(z+D) modulo n on every forward ray from an occupied site. The head also translates and its heading returns. These equalities propagate every later departure. Only the finite part in the bounding box of the simulated support can be nonzero. The blank-board solver uses future visit counts and initial colours, without the rank solver's ordering. Both solvers agree at every minimum and produce the same least-label witnesses on the 3,393 primary records and the 17-letter follow-up. Their common transfer seeds can deliberately use a larger valid label at a forced site.

For the 83 paths, [family.py](family.py) supplies a third method. After turning the initial pose north, take the horizontal coordinate in the direction of drift. Generate all visits up to the greatest such coordinate in the first period. The last |Dₓ| columns contain the full local histories. All farther sites repeat these histories and cost zero. The checker counts forced cells directly for every possible cut and verifies the numerical rank seeds on compatible words of lengths 7–11.

## Least means least even eventually

The cyclic outgoing headings determine unit displacements. A translation period of the positions makes those headings periodic. For a P-periodic tail, any other eventual period gives a common divisor period. A proper divisor of P divides P/q for some prime q dividing P. It suffices to exhibit a mismatch at each lag P/q in the cyclic headings. Equivalently, the heading word occurs in its double only at the two ends. These tests exclude both shorter initial periods and shorter eventual periods. At the reported onset the replay additionally checks failure one clock earlier, separately for position, incoming pose and full read. A longer compatible period cannot carry an earlier mismatch forever into the matched tail.

## Maximum among the observed orders

[Counts by scope](out/counts.csv) · [Combined sheet orders](out/sample/routes.csv) · [Expanded library](out/expanded/routes.csv) · [Word-by-word admissions](out/expanded/carriers.csv)

| Scope | Reported words | Distinct cyclic orders | Different required prefixes | Words admitting multiple orders | Maximum orders for one word |
|---|---:|---:|---:|---:|---:|
| 16-letter sheet | 2,219 | 1,472 | 1,345 | 460 | 51 |
| 15-letter sheet | 1,174 | 863 | 802 | 189 | 31 |
| Both sheets | 3,393 | 2,042 | 1,841 | 771 | 70 |
| Both plus the 17-letter test | 3,394 | 2,043 | 1,842 | 772 | 70 |
| Atlas through 16 | 8,475 | 3,225 | 2,906 | 1,292 | 83 |
| Atlas plus the 17-letter test | 8,476 | 3,226 | 2,907 | 1,293 | 83 |

The Atlas expansion adds 5,082 rows to the two original sheets. They come from 3,551 archived trace records or shared traces, 709 additional replay files, 26 exact repetitions and 796 new literal blank replays. Those 796 include 271 external entries with no archived turn stream and 525 published turn records. Where a numbered orientation was used, the recovered literal walk is compared with its correctly oriented cyclic turn sequence. The replay checks propagation. The remaining expansion uses the existing provenance for entry from blank. The stand-alone finite-seed checks do not depend on ancestry from blank.

For a word, the admitted required prefixes form one chain under inclusion. The longest matching required prefix determines the entire chain. Conversely, every chain ending at a required prefix can be realised at least up to that prefix by taking it as the rule word. Thus the exact maximum over all finite literal words can be found by testing the finite list of required prefixes and their ancestors. We compare cyclic orders by exact string containment at equal least period. No hash gives an equality decision.

The two-sheet maximum of 70 orders with 28 distinct least periods is attained exactly by the opening `LLRLRRLLL` in this orientation. The expanded maximum of 83 needs `LLRLRRLLLLL`. The shortest literal words for those two bounds have lengths 7 and 9 respectively, because the required opening must equal the start of the repetition of its own first n letters. The maximum **number of periods** in the expanded library is [36](out/expanded/most-periods.csv), attained at `LLRLRRLRLLLLL` and its one-L extension. These statements cover the measured library only.

## Constructing further paths

The 81 measured orders with required prefix `LLRLRRLLL` and K = 9 all have absolute drift (2,2). Turn each to make its drift (−2,+2), cut at the first minimum of x+y and translate there to (0,0). The cut gives an incoming heading that is retained for construction. Write h = x+y. Every step changes h by exactly one.

For each boundary between adjacent heights, record every crossing in chronological order. Keep the departure x coordinate and the outgoing heading. Subtract the first crossing's x from all x values in the list. This normalised list is a vertex. A row is a directed edge from the boundary below it to the boundary above. It stores all chronological departures on that height with x, incoming heading and outgoing heading, plus the shift between boundary origins. The endpoints of the graph represent the bottom and top of a strip.

The 81 orders produce 366 nonterminal boundary types and 460 rows. Following the graph from bottom to top gives 3,568 chains. Starting at the bottom, consume each requested departure from its row and check its exact pose. Any unused departure, illegal turn or wrong end pose fails. The [first construction](splice.py) checks all 3,568 chains explicitly, including independent minimum costs. Exactly 81 coincide with measured inputs. There are 3,487 additional orders at this stage.

[The second construction](joinrows.py) tests pairs of those 366 boundaries for additional one-row joins. A row begins on an upward crossing of its lower boundary. It can return down along the prescribed next crossing, or ascend across the next available upper edge and receive that excursion's ordered return. The first ascent fixes the horizontal offset. Each branch checks departure coordinates and a quarter-turn. At the end both crossing lists must be consumed. Sorting the departures by increasing x and then time for each x parity must give an initial segment of `LLRLRRLLL`. This introduces 48 rows. With 508 rows in total, the acyclic graph gives **79,546** chains. Of these 75,978 use an added row.

For every resulting cycle, the [independent checker](check_orders.cpp) works solely from the initial heading and chronological turns. Its terminal displacement is (−2,+2) with unchanged heading. Because D is fixed, each site class is given by height and x parity. Its chronological key orders events by increasing x with ties in time order. The checker proves all class words are prefixes, the largest class has nine visits, a finite seed can be constructed, the first period physically replays, the outgoing heading cycle is primitive and the least cyclic turn rotations are pairwise unequal. The checker uses exact strings. It is independent of graph completeness and shape matching. This is a finite computer-assisted proof of a lower bound.

The two additional Atlas orders of periods 548 and 1,252 lie outside that period set. They need K = 10 and K = 11. The shortest compatible words are `LLRLRRLL` and `LLRLRRLLL`. The examples and separate minima are in [the short list](out/short-list.csv).

The bounded [two-row search](twojoin.py) also examined 20,458 ordered pairs whose endpoints could complete a graph cycle, allowing one intermediate crossing list and at most nine departures per site class. No pair yielded a closing join. The result says nothing about wider replacements or unseen boundaries.

