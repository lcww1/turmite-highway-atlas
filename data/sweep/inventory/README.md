# One seven-letter rule admits at least 79,546 highways

**14 December 2026.** [Try the paths](out/explorer.html) · [Check the proof](Proof.md) · [Compare three long highways](Giants.md) · [Reproduce the results](Reproduce.md)

What can the same ant do if it starts on a finite set of painted cells? For the rule `LLRLRRL`, we found **79,546 different ordered paths** that translate from the first move. Each has a finite starting pattern and an exact least period. A path is identified up to a cyclic cut, translation and rotation. Two paths of equal period can still be different. In this construction alone, **16,513** orders have period 808 and another 16,513 have period 856.

The [seven-letter blank-start record](https://github.com/lcww1/turmite-highway-atlas/blob/59de44e0a0ede5b3f910556ffd12ec540877a132/rules/07/LLRLRRL.md) has one outcome, period 296. The much larger count concerns **prepared starts**. It measures neither the frequency of these outcomes under random perturbations nor the total number possible. A finite construction cannot settle whether there are infinitely many.

## How the count grew

The starting point was the Atlas inventory of 2,219 reported sixteen-letter rules. A comparison with the fifteen-letter sheet suggested a way to read the shortest necessary opening of a rule directly from its path. The [proof](Proof.md) shows exactly when a prepared start can transfer an ordered path to another word. For a fixed path it also gives the least number of cells that must be painted.

We applied that test to every positive row in the [pinned coverage register through length 16](https://github.com/lcww1/turmite-highway-atlas/blob/59de44e0a0ede5b3f910556ffd12ec540877a132/data/coverage/rules.csv). The 8,475 positive rows give 3,225 distinct cyclic orders. Of those orders, 81 can be followed by `LLRLRRL`. We used those 81 as building blocks.

| Construction stage | Orders | Least periods |
|---|---:|---:|
| Compatible orders from the Atlas | 81 | 31 |
| Join diagonal sections at matching crossings | 3,568 | 60 |
| Add 48 compatible diagonal sections and join again | **79,546** | **66** |

The counts are cumulative. All 79,546 verified paths have drift (−2,+2) in the common construction frame. Their periods run from 168 to 1,240. The independent [cycle checker](check_orders.cpp) accepts only a list of turns and starting headings. It checks 65,402,336 departures, constructs finite seeds and tests exact periods and uniqueness. [Counts by period](out/spliced/extended.csv) · [Explicit cycles, gzip](out/spliced/orders.txt.gz)

Crossing order matters. On each side of a diagonal, write down where the path crosses, in which direction and in what order. At a matching boundary an excursion can use the section of another path. An individual replacement must still obey the local turn rule. We checked the full assembled walks, so the numerical lower bound can be verified separately from the procedure that found them.

## A family of rules

The 79,546 paths work for any nonempty word whose infinite repetition begins **LLRLRRLLL**. The two shorter literal words `LLRLRRL` and `LLRLRRLL` both qualify by wrapping. Two more measured paths need longer matching prefixes.

| Literal rule | Orders in the observed library | Additional period outside the 79,546 | Lower bound on orders | Distinct periods witnessed |
|---|---:|---|---:|---:|
| `LLRLRRL` | 81 | — | 79,546 | 66 |
| `LLRLRRLL` | 82 | 548 | 79,547 | 67 |
| `LLRLRRLLL` | 83 | 548 and 1,252 | 79,548 | 68 |

The [explorer](out/explorer.html) lets you choose any of the 79,546 constructions, step through it and save the exact starting cells. Select **Atlas sources** for the 81–83 measured orders and their references. On GitHub, download the HTML and open it locally. It works offline.

Gajardo, Lutfalla and Rao's [*Ants on the highway*, §3](https://arxiv.org/pdf/2409.10124#page=8) lists `LLRLRRLL` as a candidate for infinitely many highways. Their simulation table groups results by period. The separate period counts here allow that distinction. Their infinite construction uses `LLRLRL`. The [Lean construction of periods 272 + 64k](https://github.com/lcww1/turmite-lean/tree/b778a82591a37b917489a9938c323fc2fde68c0d/studies/eight-trillion/highway) uses the opening `LLRLRRLRL`. Our opening differs at the eighth turn. We used the same idea of ordered diagonal crossings, with a finite graph of compatible pieces. No priority claim is made.

## Audit of the original proposal

The public Atlas had already incorporated the proposed sixteen-letter sheet and its 36-case pilot. We reconciled all expected rule names, volunteer numbers, mirror assignments, strata, periods, displacements and pilot ranks with the published evidence. We reran the Atlas literal and numbered blank validators and independently checked the literal blank walks, forward propagation, winding, minimality and three onset clocks. The same checks covered the fifteen-letter comparison sheet. [Roster and stratification](out/crosswalk.csv) · [Validation log](checks/official.log) · [All minima](out/minima.csv)

| Sheet | Pilot checked | Remaining checked | Period departures | Literal moves to full onset plus one period |
|---|---:|---:|---:|---:|
| 16 | 36 | 2,183 | 2,688,982 | 16,862,162,068 |
| 15 | 36 | 1,138 | 36,269,034 | 8,613,526,692 |

All 3,393 passed. We found zero contradictory, unresolved or resource-stopped cases in those lists. The sixteen-letter pilot alone covers 1,862,564 departures. The remaining cases matter. Among them 54 show a delay of at least one whole period between the position and full-event onsets. No such case occurs in the sixteen-letter pilot. Among fifteen-letter records there are 25, again all outside the pilot.

For the sixteen-letter sheet, the median number of painted sites needed at the recorded full-event cut is 23. Optimising the cut reduces the median to 18 and strictly helps 2,165 of 2,219 records. Requiring identical numerical reads raises the optimised median to 22. For the fifteen-letter sheet the corresponding medians are 22, 17 and 21. For a small test, a word of 15 or 16 letters with only the final letter R needs two painted sites at phase 4. With length n, put n−1 at (1,−1) and n−2 at (1,0), then start north at (0,0).

The [longest related cases](Giants.md) yielded a second result. Two distinct minimum starts transfer across both giant words. The next word, of length 17, also carries a third route of period 320,374,420. Its original volunteer descriptor was found before simulation. Its geometry refutes an exact 14-cell prediction in just one interior row.

## What remains open

A natural next step is a formal proof of the site-history criterion and a small verified checker for the explicit orders. To seek infinity, enlarge the set of boundary patterns with a clear drift and visit limit, or find turns that recur across successive strips. The finite graph here has no directed cycle. A bounded two-line search found none closing one either. The construction leaves other interfaces, larger drifts and longer site histories open.

