# Audit of the finite diagonal graph

15 December 2026 · [Input graph](graph.json) · [Independent checker](verify.py) · [Period counts](period.csv)

The graph certifies **2,962,074,298 distinct cyclic orders** with **120 distinct least positional periods**, from 168 through 1,560. Exactly 1,073,741,824 orders have least period 1,512 and as many have least period 1,560. Neither 548 nor 1,252 occurs. These are constructive lower bounds for a finitely painted start. No statement about random frequencies, completeness or a blank start follows from the graph.

## Reproduction

Use ordinary Python 3.10 or later with assertions enabled. The optional second argument to the first command names an existing writable directory for three regenerated histograms.

```sh
python3 verify.py graph.json
python3 controls.py
```

The [log](check.log) includes the SHA-256 of the exact graph. The checker needs no graph-building software, historical examples or simulation package. [Negative controls](controls.py) reject eight alterations before the hash test.

## What each row means

The rule is `LLRLRRL`, or any nonempty word whose infinite repetition starts `LLRLRRLLL`. Directions 0,1,2,3 are north, east, south and west, with positive y north. Read the old colour, take the indicated quarter turn, increment the colour modulo word length and move one step. Only finitely many sites may initially differ from colour zero.

Height is x+y. Vertex 0 is the bottom sentinel and −1 the top sentinel. The 528 other vertices describe crossings of boundaries between adjacent heights. Each entry is the departure x and outgoing heading. The first crossing is upward, the last downward and directions alternate. The first x is the coordinate origin for that boundary.

A graph edge stores one height, its lower and upper boundary IDs, the x shift between those origins and a chronological list of local departures. Each entry gives x relative to the lower origin, incoming heading d and outgoing heading g. Reconstruct the previous departure at x−X[d], with X the horizontal component of the relevant unit move. Keep that x for an incoming upward crossing, subtract the upper shift for an incoming downward crossing. The outgoing departure belongs to the upper list if ascending and the lower list if descending. The checker requires exact equality of both ordered lists. Merely matching the multiset would fail to specify the traversal.

Every ordinary row begins on an ascent from below and ends on a descent to below. Every ascent out of the row must have the next local arrival from above and every descent must have the next local arrival from below if present. The bottom starts at the origin facing south. Its last ascent is followed by a checked final descent to (−2,2), again facing south. A single rotation can normalise the heading to north.

**Composition.** For the top row the ordered lower-boundary excursions are immediate. By downward induction suppose the entire portion above a row provides its ordered roster of excursions, each returning after finitely many events. Substitute the next such excursion at each local ascent. The paired upper list guarantees the correct return pose, and the alternation check identifies the next local event. Every required upper excursion is used once. This consumes the complete row and the entire portion above, leaving exactly the specified lower excursions. The special bottom therefore makes one continuous walk using every listed departure, with no detached cycles. The interfaces alone do not prove this without their local ordering checks.

## Finite starts

At one height, sites modulo the full drift (−2,2) split by x parity. For a physical x, a generator event at xᵢ of that parity arrives in copy (xᵢ−x)/2 when this integer is nonnegative. The full list of turns is consequently sorted by increasing xᵢ with chronological ties. Each physical site gets a suffix. On each of the 877 graph edges, both full lists are prefixes of `LLRLRRLLL`. Every complete graph path reaches class size nine.

A suffix beginning at rank r, counted from zero, needs no paint when its letters equal the opening of the same length. Otherwise paint with r. The checker verifies 1 ≤ r ≤ 6 at every such site. This works for every qualifying length, whose minimum is seven by the elementary prefix test. Only finitely many sites between the extreme generating x values can need paint. Induction over individual departures proves the proposed walk indefinitely. Infinitely many fresh sites further forward in each class require the full prefix, so the opening is necessary as well.

A site failing the blank comparison costs at least one. The displayed assignment attains that lower bound independently at each site. The [support histogram](bottom_seed.csv) counts minima for the prescribed bottom cut, from 40 to 2,398. Optimising over cyclic cuts is a different question.

## Leastness, distinctness and counting

The minimum height occurs exactly three times in a period, at x = 0, 0, 1. The next such visit is at x = −2. Any shorter eventual translation would impose a proper divisor period on the outgoing directions. The multiplicity must divide both components of (−2,2), so only a double traversal is possible. A half-period displacement would preserve height and pair the bottom visits, contradicting their odd number.

Equal cyclic turns would align two walks by a translation, a cyclic cut and a rigid rotation. The common full drift forces that rotation to be the identity. A cut must send the bottom to the bottom. The three cyclic increments in x there are 0, +1, −3, so only the initial bottom cut can match. The full ordered walk recovers each normalised boundary signature. All 528 internal signatures are distinct and there are no parallel edges, hence one walk determines one graph path. This counts chronological walks, without identifying a walk with its reversal. Reflection complements turns and would require an R-first word on fresh sites.

The graph is acyclic and all edges lie on complete paths. A forward histogram adds the number of local departures at each row. Independently, a backwards count adds the length of each visited boundary signature, because every move crosses exactly one boundary. Its coefficients are packed as base-2³² digits. Every coefficient is bounded by the independently counted total of less than 2³² paths. The two polynomials agree exactly. A third tally multiplies the number of paths through each boundary by its number of crossings. This recovers the total **4,345,898,026,336** departures. The [height histogram](rows.csv) runs from 15 to 103 rows per walk. This is a finite executable check with a mathematical composition argument.

