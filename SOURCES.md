# Sources and prior reports

Rule determinations were reviewed on **9 December 2026**. The separate shape review was completed on **10 December 2026**. The attribution question is whether somebody had reported a highway for the same blank-start rule. A whole-word L/R complement is a reflection with the same physical clock. Rotating a rule changes which turn is taken on an untouched cell. Finite seeds, cyclic rule rotations and different rules with similar-looking paths need separate evidence.

## What each assessment means

| Assessment | Rules | Basis |
|---|---:|---|
| Previously reported | 3,226 | A source identifies the literal word or its mirror and supplies matching period and displacement. |
| Previously reported family | 2 | The literal rule extends a publicly described opening whose later letters never affect the walk. |
| Earlier escape flag | 1 | The volunteer database recorded an unclassified escape. The present result determines its period and proves propagation. |
| Apparently novel | 25 | No earlier highway determination for this literal blank start was located in the checked material. Five of the fifteen survey cases in this group had earlier finite board exits in an independent morphology scan. The relevant rule pages link those observations. |

The source column links each positive report to a rule query, a pinned data row or the family description. For an apparently novel case it links a checked database entry, including its neutral ID 0. An unindexed experiment, a different naming convention or an older source can change that assessment. Dated corrections are welcome through a repository issue with the literal word or mirror, starting condition, source and any measured period or displacement.

## The volunteer catalogue

We credit **Langton’s Ant Project and its volunteers** for their distributed search and public rule and highway databases. In their two-dimensional numbering convention, complement every letter if the word ends in L. Encode L as 0 and R as 1 with the first letter least significant. Thus local `LR` maps to rule 2. The original local word, its initial phase and its signed physical coordinates are retained in all atlas data. [Project and database](https://langtonsant.es/) · [Downloads and ID definitions](https://langtonsant.es/downloads.php) · [Attribution terms](https://langtonsant.es/tos.php)

We compared the June 2023 and September 2026 maps with the November 2026 map over the atlas rule numbers. Every listed number retained its September assignment in November. For the 3,215 positive numbered assignments, the historical descriptor agrees with the local period and the sorted absolute drift components. Live rule pages can change. ID 0 means the project found no period in its search. ID 1 records a large escape with undetermined periodicity. A shared database ID alone is insufficient to identify an ordered path. [June 2023 rule map](https://www.langtonsant.es/downloads/db/200M.csv.gz) · [September 2026 rule map](https://www.langtonsant.es/downloads/db/500M.csv.gz) · [November 2026 rule map](https://langtonsant.es/downloads/db/510M.csv.gz)

## Independent censuses and papers

**T. S. (Tim) McNamara**, *turmite-autoresearch*. We checked the exact whole-word mirror against the rule census, the rectangle-certificate results and the larger-board rechecks. For a positive match we compared period and signed displacement in the two fixed coordinate conventions. In McNamara’s mirrored word and east/south coordinates both signed components are the negatives of the local east/north components. The pinned census file still matched the public December revision on the review date. His finite morphology scan can also establish an earlier board exit. [Rule census](https://github.com/timClicks/turmite-autoresearch/blob/a9dfa4db41fd804621538207b652c955bd8db982/research-outputs/data-papers/rule-census/rule_census.csv) · [Rectangle certificates](https://github.com/timClicks/turmite-autoresearch/blob/a9dfa4db41fd804621538207b652c955bd8db982/experiments/archive/2026-10-highway-decider/results/decide_all.csv) · [Larger-board rechecks](https://github.com/timClicks/turmite-autoresearch/tree/a9dfa4db41fd804621538207b652c955bd8db982/experiments/archive/2026-10-late-highway-board-check/results/recheck) · [Data licensing and credit](https://github.com/timClicks/turmite-autoresearch/blob/a9dfa4db41fd804621538207b652c955bd8db982/LICENSE.md)

Two particularly late reports are McNamara’s. The period-832 path begins at 33,024,051,963 moves. The period-17,552 path begins at 81,400,137,460. Both local blank replays recover those exact path onsets. [Period-832 source row](https://github.com/timClicks/turmite-autoresearch/blob/a9dfa4db41fd804621538207b652c955bd8db982/experiments/archive/2026-10-late-highway-board-check/results/recheck/RLLLRLLLL.csv#L2) · [Period-17,552 source row](https://github.com/timClicks/turmite-autoresearch/blob/a9dfa4db41fd804621538207b652c955bd8db982/experiments/archive/2026-10-b5-late-highways/results/confirm_p17552_grid65536.csv#L2)

**Shaun Mackey**, *The Ant Census*, describes the RRLRRL opening, the period-18 path starting at step 38, and why the unused later letters cannot change the walk. His six-colour opening is the exact mirror of LLRLLR. The two family-only entries acknowledge that result. [The Ant Census](https://zencss.com/shaunmackey/projects/ant-census/index.html)

**Anahí Gajardo, Victor Lutfalla and Michaël Rao**, *Ants on the highway*, provide the classical period-104 example and the broader theory and experiments on generalised ants. The review also consulted Lutfalla’s rule-specific studies and the symmetry work of Gale, Propp, Sutherland and Troubetzkoy. For priority, each outcome must apply to the literal zero background under review. The ten east-frontier cases without a matching catalogue record were additionally searched under their literal and complemented spellings. [Ants on the highway](https://arxiv.org/abs/2409.10124) · [Sideways on the highways](https://arxiv.org/abs/2505.05426) · [The LLLR generalised Langton’s ant](https://arxiv.org/abs/2506.10482) · [Further Travels with My Ant](https://arxiv.org/abs/math/9501233)

## Rule priority and path geometry

All 25 apparently novel blank-start determinations now have a separate shape assessment. **17** have an earlier example of the same ordered traversal. **7** more have a verified earlier edge footprint traversed in a different order or at a different speed. One drawing has no earlier match in the compared material. The two comparisons preserve the exact unit lattice edges. A traversal match additionally preserves the order of every turn. Each positive row links the earlier numbered rule. [The twelve newly checked cases and search limits](SHAPES.md) · [All 25 rule and geometry assessments](catalogue/apparently-novel.md)

## Earlier public records from this project

The companion Field Atlas published the five late east-frontier theorems, sufficient entrances, lower bounds and full period traces. Those records provide provenance for this project’s work. The present archive refines the entrance bounds to exact path, pose and full-event onsets. [Five certified rules](https://github.com/lcww1/turmite-field-atlas/blob/262992a554f574884663c53778823889687d74f0/data/late-highways/certified-rules.csv) · [Proof-audit receipts](https://github.com/lcww1/turmite-field-atlas/blob/262992a554f574884663c53778823889687d74f0/data/late-highways/proof-audit-receipts.json)
