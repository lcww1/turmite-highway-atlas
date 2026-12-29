# Sources and prior reports

On 28 December 2026, [seven twelve-letter rules](data/late-twelve/README.md) were matched to [rayhandestian/slow-ants](https://github.com/rayhandestian/slow-ants/tree/61343926361fb79d435f2beccc10117af84f2507). Each match preserves the phase of the blank start. The illustrated comparisons for those seven use the 4,832 plates immediately preceding this addition.

The original 3,254 rule determinations were reviewed on **9 December 2026**. The separate shape review was completed on **10 December 2026**. The attribution question is whether somebody had reported a highway for the same blank-start rule. A whole-word L/R complement is a reflection with the same physical clock. Rotating a rule changes which turn is taken on an untouched cell. Finite seeds, cyclic rule rotations and different rules with similar-looking paths need separate evidence.

## LLLRR · 28 December 2026

[Josh Miller (Wander)](https://github.com/josh150/rrrll-finite-starts/tree/281f753996d91165139c4d9750fe4defdf0fe660) directed the RRRLL finite-start proof, extending the [blank-grid result](https://github.com/josh150/rrrll-logarithmic-growth). His README identifies the mirror rule and proposes the OP-08 application. See [Miller’s AI and source credits](https://github.com/josh150/rrrll-finite-starts/blob/281f753996d91165139c4d9750fe4defdf0fe660/README.md#credit) and [notice](https://github.com/josh150/rrrll-finite-starts/blob/281f753996d91165139c4d9750fe4defdf0fe660/NOTICE). [Tim McNamara](https://github.com/timClicks/turmite-autoresearch/blob/5bb9d76c815394e5b94321d708c6b95d2f9eec30/experiments/active/2026-11-survivor-slow-growers/README.md#L302-L344) highlighted the result in the slow-grower census and explained the box-size comparison and phase restriction. [Liam Welsh (lcww1), with Codex](https://github.com/lcww1/turmite-lean/tree/9b4d631c229ab18913abc1131300162fc13b6da5/studies/lllrr), independently rebuilt the proof and formalised the reflection, return-excursion consequences and transfer to the blank powers. This is a computational check and integration. No claim of independent discovery or human review is made.

## What each assessment means

| Assessment | Rules | Basis |
|---|---:|---|
| Priority unassessed | 879 | [838 sixteen-letter cases](FRONTIER.md) and two twelve-letter groups of [20](data/radeon-twelve/README.md) and [21](data/radeon-ten/README.md) have no priority assessment. Drawing comparisons use the illustrated index before each addition. |
| Previously reported | 3,961 | A source identifies the literal word or its mirror and supplies matching period and displacement. |
| Previously reported family | 2 | The literal rule extends a publicly described opening whose later letters never affect the walk. |
| Repetition of a reported rule | 8 | Repeating a reported five-, seven- or eight-letter turn word gives the same head path. Each literal colour trace has a separate atlas proof. |
| Earlier escape flag | 1 | The volunteer database recorded an unclassified escape. The present result determines its period and proves propagation. |
| Apparently novel | 29 | No earlier highway determination for this literal blank start was located in the checked material. Five of the fifteen survey cases in this group had earlier finite board exits in an independent morphology scan. The relevant rule pages link those observations. |

The source column links each positive report to a rule query, a pinned data row or the family description. For an apparently novel case it links a checked database entry, including its neutral ID 0. An unindexed experiment, a different naming convention or an older source can change that assessment. Dated corrections are welcome through a repository issue with the literal word or mirror, starting condition, source and any measured period or displacement.

## The volunteer catalogue

We credit **Langton’s Ant Project and its volunteers** for their distributed search and public rule and highway databases. In their two-dimensional numbering convention, complement every letter if the word ends in L. Encode L as 0 and R as 1 with the first letter least significant. Thus local `LR` maps to rule 2. The original local word, its initial phase and its signed physical coordinates are retained in all atlas data. [Project and database](https://langtonsant.es/) · [Downloads and ID definitions](https://langtonsant.es/downloads.php) · [Attribution terms](https://langtonsant.es/tos.php)

We compared the June 2023 and September 2026 maps with the November 2026 map over the atlas rule numbers. Every listed number retained its September assignment in November. For the original 3,215 positive numbered assignments, the historical descriptor agrees with the local period and the sorted absolute drift components. Live rule pages can change. ID 0 means the project found no period in its search. ID 1 records a large escape with undetermined periodicity. A shared database ID alone is insufficient to identify an ordered path. [June 2023 rule map](https://www.langtonsant.es/downloads/db/200M.csv.gz) · [September 2026 rule map](https://www.langtonsant.es/downloads/db/500M.csv.gz) · [November 2026 rule map](https://langtonsant.es/downloads/db/510M.csv.gz)

The 30 additions in v1.2.0 brought v1.2.0 to 3,245 positive numbered assignments. The individual volunteer records display dates from 19 April to 14 July 2019. We checked all 30 live rule pages on 10 December 2026 and matched the numbered ID, period, drift magnitudes and winding. Every one of the 30 already appears in the June 2023 map. The first 255 numbered assignments cover all L-first literal words through length eight after whole-word reflection. They contain 43 positive highway assignments and 212 entries with ID 0 in November. The highway status of an ID 0 word remains open under this test. McNamara’s 29 rectangle certificates and one billion-move census row agree with all 30 local path onsets, periods and signed drifts after the fixed coordinate conversion. His published turn cycles also match all 30. Each rule card links its numbered record and both McNamara rows. [Three dated map extracts](data/short-rules/volunteer-map.csv) · [Per-rule source rows](data/short-rules/comparisons.csv) · [Source file digests](data/shape-review/search.json)

## Independent censuses and papers

**T. S. (Tim) McNamara**, *turmite-autoresearch*. We checked the exact whole-word mirror against the rule census, the rectangle-certificate results and the larger-board rechecks. For a positive match we compared period and signed displacement in the two fixed coordinate conventions. In McNamara’s mirrored word and east/south coordinates both signed components are the negatives of the local east/north components. The pinned census file still matched the public December revision on the review date. His finite morphology scan can also establish an earlier board exit. [Rule census](https://github.com/timClicks/turmite-autoresearch/blob/a9dfa4db41fd804621538207b652c955bd8db982/research-outputs/data-papers/rule-census/rule_census.csv) · [Rectangle certificates](https://github.com/timClicks/turmite-autoresearch/blob/a9dfa4db41fd804621538207b652c955bd8db982/experiments/archive/2026-10-highway-decider/results/decide_all.csv) · [Larger-board rechecks](https://github.com/timClicks/turmite-autoresearch/tree/a9dfa4db41fd804621538207b652c955bd8db982/experiments/archive/2026-10-late-highway-board-check/results/recheck) · [Data licensing and credit](https://github.com/timClicks/turmite-autoresearch/blob/a9dfa4db41fd804621538207b652c955bd8db982/LICENSE.md)

Two particularly late reports are McNamara’s. The period-832 path begins at 33,024,051,963 moves. The period-17,552 path begins at 81,400,137,460. Both local blank replays recover those exact path onsets. [Period-832 source row](https://github.com/timClicks/turmite-autoresearch/blob/a9dfa4db41fd804621538207b652c955bd8db982/experiments/archive/2026-10-late-highway-board-check/results/recheck/RLLLRLLLL.csv#L2) · [Period-17,552 source row](https://github.com/timClicks/turmite-autoresearch/blob/a9dfa4db41fd804621538207b652c955bd8db982/experiments/archive/2026-10-b5-late-highways/results/confirm_p17552_grid65536.csv#L2)

**Shaun Mackey**, *The Ant Census*, describes the RRLRRL opening, the period-18 path starting at step 38, and why the unused later letters cannot change the walk. His six-colour opening is the exact mirror of LLRLLR. The two family-only entries acknowledge that result. [The Ant Census](https://zencss.com/shaunmackey/projects/ant-census/index.html)

**Anahí Gajardo, Victor Lutfalla and Michaël Rao**, *Ants on the highway*, provide the classical period-104 example and the broader theory and experiments on generalised ants. The review also consulted Lutfalla’s rule-specific studies and the symmetry work of Gale, Propp, Sutherland and Troubetzkoy. For priority, each outcome must apply to the literal zero background under review. The ten east-frontier cases without a matching catalogue record were additionally searched under their literal and complemented spellings. [Ants on the highway](https://arxiv.org/abs/2409.10124) · [Sideways on the highways](https://arxiv.org/abs/2505.05426) · [The LLLR generalised Langton’s ant](https://arxiv.org/abs/2506.10482) · [Further Travels with My Ant](https://arxiv.org/abs/math/9501233)

## Rule priority and path geometry

All 29 apparently novel blank-start determinations now have a separate shape assessment. **17** have an earlier example of the same ordered traversal. The other **12** have a verified earlier edge footprint traversed in a different order or at a different speed. MrCamoga’s 11 October 2026 record supplies the period-980 comparison for P2,788. [Dated volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=505246587&fields=1023) The two comparisons preserve the exact unit lattice edges. A traversal match additionally preserves the order of every turn. Each positive row links the earlier numbered rule. [The twelve newly checked cases and search limits](SHAPES.md) · [All 25 rule and geometry assessments](catalogue/apparently-novel.md)

## Earlier public records from this project

The companion Field Atlas published the five late east-frontier theorems, sufficient entrances, lower bounds and full period traces. Those records provide provenance for this project’s work. The present archive refines the entrance bounds to exact path, pose and full-event onsets. [Five certified rules](https://github.com/lcww1/turmite-field-atlas/blob/262992a554f574884663c53778823889687d74f0/data/late-highways/certified-rules.csv) · [Proof-audit receipts](https://github.com/lcww1/turmite-field-atlas/blob/262992a554f574884663c53778823889687d74f0/data/late-highways/proof-audit-receipts.json)

## First shape-index addition

Langton’s Ant Project dates rule 535 to 3 January 2019 and rule 416 to 19 April 2019. Their IDs in the three dated maps and their live descriptors agree with the new replays. McNamara’s pinned rectangle certificates and turn cycles agree with both periods, signed drifts, path onsets and ordered traversals under the whole-word mirror. These two additions bring the numbered positive assignments in the atlas to 3,247. [Numbered reports, certificates and turn cycles](data/shape-index/first-addition.json)

## The period-332 report and drawing

McNamara's October larger-board replay of `RRRLR` reports period 332, displacement (−2, +2) in its convention and path onset 8,817,703,943. The whole-word mirror and axis conversion give (+2, −2) for the atlas word `LLLRL`. The two longer spellings repeat this word. Their prior attribution follows from that relationship. The atlas records three direct blank-start certificates. [Pinned source row](https://github.com/timClicks/turmite-autoresearch/blob/a9dfa4db41fd804621538207b652c955bd8db982/experiments/archive/2026-10-late-highway-board-check/results/recheck/RRRLR.csv#L2) · [Offline source copy](data/period-332/mcnamara-recheck.csv)

Four v1.4.0 records already draw this 24-edge spatial repeat. The ordered period-332 traversal is new to the illustrated atlas. The checked McNamara seed table and archived volunteer replay cycles contain no matching turn word. On 10 December 2026 the live volunteer queries returned 144 records with period 332, drift magnitudes (2, 2) and winding ±54. Neither of their two descriptor IDs supplies a rule with the required 27-turn opening in the corresponding orientation. The claim about the first archived turn sequence is limited to these sources. The board report already describes the same blank-start highway. [Numbered records, dates and words](data/period-332/volunteer-records.csv) · [Source queries and checks](data/period-332/certificate.json) · [Earlier illustrated shape](https://github.com/lcww1/turmite-highway-atlas/blob/v1.4.0/shapes/a4f247deee76e60d0f99.html)

## LLRLRL on 12 December 2026

Anahí Gajardo, Victor H. Lutfalla and Michaël Rao, [*Ants on the highway*](https://doi.org/10.1007/s11047-025-10018-9), *Natural Computing* **24** (2025), 497–509. We checked the journal text itself, especially Definition 1 (p. 498), Definition 2 (pp. 499–500), §3 (p. 503), Theorem 3 (pp. 505–506) and Figure 14 (p. 508). [Tim McNamara’s earlier certificate](https://github.com/timClicks/turmite-autoresearch/tree/9f933d66bcbdf405a81095a7c95a655773cf95b4/experiments/archive/2026-12-05-llrlrl-highway) supplies the comparison word. We independently reproduced the blank start and compared it with the printed zero-link pattern. See [verification and scope](data/period-220/README.md).

## The period-340 report

Tim McNamara’s [board recheck for RRRRRLR](https://github.com/timClicks/turmite-autoresearch/blob/a9dfa4db41fd804621538207b652c955bd8db982/experiments/archive/2026-10-late-highway-board-check/results/recheck/RRRRRLR.csv#L2) records a path onset of 2,380,778,934, a period of 340 and displacement (−2, −2) in the source convention. The mirror and axis conversion give (+2, +2) in this atlas. The seven-letter determination is previously reported. The attribution of its fourteen-letter double follows by repetition. [Source row](data/period-340/mcnamara-recheck.csv)

The board report supplies the period and drift. We did not locate an earlier explicit turn sequence for this traversal in the materials checked on 12 December 2026. The [566 McNamara turn cycles](https://github.com/timClicks/turmite-autoresearch/blob/a9dfa4db41fd804621538207b652c955bd8db982/experiments/archive/2026-10-highway-preconditions/results/seeds.tsv), the four archived replay samples and the [numbered rules](data/period-340/volunteer-records.csv) gave no match. In the volunteer descriptor snapshot we screened multiples of 340 for the corresponding displacement and winding up to reflection. IDs 60,639, 195,614 and 572,941 qualified. The live queries for 340 and 680 moves returned 22 records. All fail the required 28-turn opening in both orientations. The [certificate](data/period-340/certificate.json) records the queries and sample sizes. “First archived here in reviewed sources” concerns the explicit cycle. It makes no priority claim for discovering the highway.

## The 40-edge drawing

Tim McNamara’s [larger-board recheck](https://github.com/timClicks/turmite-autoresearch/blob/a9dfa4db41fd804621538207b652c955bd8db982/experiments/archive/2026-10-late-highway-board-check/results/recheck/RRLRLRL.csv#L2) reports the mirror RRLRLRL with period 196, displacement (−2, +2) in the source convention and onset 1,880,688,044. The atlas word LLRLRLR has displacement (+2, −2). Repeating the seven-letter spelling transfers its entire path. We replayed each literal from blank to determine all three clocks. [Pinned source row](data/period-196/mcnamara-recheck.csv)

The drawing and the precise order of the 196 turns have earlier examples. MrCamoga recorded [316,843](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=316843&fields=1023) on 11 February 2020 and [469,588](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=469588&fields=1023) on 9 April 2020. Their assignments to highways 229 and 198 agree across all three dated maps. We replayed both rules from blank. Reflecting the first trace and starting at zero-based phase 194 recovers the atlas turn sequence. The second already agrees from phase zero. The [first trace](data/period-196/316843.csv) and [second trace](data/period-196/469588.csv) preserve their physical coordinates and reads. The [certificate](data/period-196/certificate.json) records the live descriptors separately from our measured onset times. Matching a period, displacement, winding or visit histogram alone cannot establish a traversal.

MrCamoga recorded [37,888](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=37888&fields=1023) on 13 July 2019. The earlier atlas already had a propagation replay for this 16-letter rule. Its period-880 plate and exact onset measurements enter the illustrated catalogue in v1.7.0. The [comparison ledger](data/period-196/earlier.csv) gives the source links, authors, dates and archived replay rows for it and ten longer 324-move examples by MrCamoga and Faxium. The review on 12 December 2026 establishes prior examples for the drawing and both illustrated orders. It makes no claim that the ten demonstrated orders exhaust this drawing.

## One right turn in the rule

The comparison is limited to blank starts of lengths 7–16 with a single penultimate R, plus repeated spellings. The earlier [rule 11 record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=11&fields=1023) dates the drawing to at least 19 April 2019. It does not determine the other walks. The review separates a prior report of the rule from evidence for the exact order of turns.

| Length | Rule determination | Evidence for the traversal |
|---|---|---|
| 7 | [McNamara’s larger-board recheck](data/period-340/mcnamara-recheck.csv) | First archived here in the [v1.6.0 comparison](#the-period-340-report). |
| 8 | [McNamara’s recheck](https://github.com/timClicks/turmite-autoresearch/blob/a9dfa4db41fd804621538207b652c955bd8db982/experiments/archive/2026-10-late-highway-board-check/results/recheck/RRRRRRLR.csv#L2) | The [Field Atlas trace](https://github.com/lcww1/turmite-field-atlas/blob/418d722c3c4c8c0fc264b9e171241bf27ced81c0/data/short-sweep/periods.csv#L10116-L10511) agrees on every departure. Repeating the word gives the same turns. |
| 9 | [McNamara’s board check](rules/09/LLLLLLLRL.md) | [Explicit mirrored cycle](https://github.com/timClicks/turmite-autoresearch/blob/a9dfa4db41fd804621538207b652c955bd8db982/experiments/archive/2026-10-highway-preconditions/results/seeds.tsv#L560). |
| 10 | [McNamara’s recheck](https://github.com/timClicks/turmite-autoresearch/blob/a9dfa4db41fd804621538207b652c955bd8db982/experiments/archive/2026-10-late-highway-board-check/results/recheck/RRRRRRRRLR.csv#L2) | Earlier period and drift. No earlier explicit matching 508-turn cycle found in this review. |
| 11 | MrCamoga’s [1,535](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=1535&fields=1023), 23 April 2019 | Fresh replay and [McNamara’s published turns](https://github.com/timClicks/turmite-autoresearch/blob/a9dfa4db41fd804621538207b652c955bd8db982/experiments/archive/2026-10-highway-preconditions/results/seeds.tsv#L242). |
| 13 | MrCamoga’s [6,143](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=6143&fields=1023), 23 April 2019 | Fresh replay of the numbered word, with matching order up to reflection and phase. |
| 12, 14, 15, 16 | Apparently novel in this review | Earlier drawing. No earlier matching turn sequence found. |

**Review scope on 12 December 2026.** The [numbered records](data/single-right/live.json) for 3,071, 12,287, 24,575 and 49,151 have ID 0 after 100 million moves. The [three dated maps](data/coverage/evidence/assignments.csv) agree. The [volunteer descriptors](https://langtonsant.es/downloads/db/highways.csv.gz) and [visit histograms](https://langtonsant.es/downloads/db/highways_hist.csv.gz) had 1,131,111 and 3,133,633 rows respectively. Even allowing multiples of the period with proportional displacement and winding of either sign, neither file had an eligible entry for these four cycles. We found no match in the four archived replay samples, McNamara’s 566 seed cycles or the rule reports in the coverage ledger. We also checked the literal words and mirrors against indexed results and recent text and data changes in [turmite-autoresearch](https://github.com/timClicks/turmite-autoresearch/compare/a9dfa4db41fd804621538207b652c955bd8db982...9f933d66bcbdf405a81095a7c95a655773cf95b4). Absence from this review is provisional. A dated example can change the attribution.

**Short rules.** The [Field Atlas sweep](https://github.com/lcww1/turmite-field-atlas/tree/418d722c3c4c8c0fc264b9e171241bf27ced81c0/data/short-sweep) independently provides 45 primitive blank-start certificates. All 45 sets of clocks and traces agree. Three eight-letter words on other drawings now have linked external certificates and verified local traces in the coverage ledger, pending their own plates. Their doubles inherit the paths. The earlier atlas count of four unresolved eight-letter reports described the sources then included.

## The 80-edge drawing

[Tim McNamara’s larger-board check](https://github.com/timClicks/turmite-autoresearch/blob/a9dfa4db41fd804621538207b652c955bd8db982/experiments/archive/2026-10-late-highway-board-check/results/recheck/RLLLRLLR.csv#L2) reports the mirror `RLLLRLLR`, period 564 and path onset 9,528,886,230. The [Field Atlas certificate](https://github.com/lcww1/turmite-field-atlas/blob/418d722c3c4c8c0fc264b9e171241bf27ced81c0/data/short-sweep/highways.csv#L46) and [all 564 departures](https://github.com/lcww1/turmite-field-atlas/blob/418d722c3c4c8c0fc264b9e171241bf27ced81c0/data/short-sweep/periods.csv#L10844-L11407) agree with the literal eight-letter replay. Its double inherits the path by repetition and has a separate physical trace here. The volunteer records for [145](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=145&fields=1023) and [37,265](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=37265&fields=1023) have no highway assignment. Those finite searches ended at 100 million moves.

The earlier numbered records below concern longer rules. A fresh replay of the rule from each dated record establishes the drawing and order. In particular, the order of `LRRRLRRL` was already present in a rule recorded in May 2020. We make no novelty claim for the rule, its drawing or its traversal.

| Number | Contributor | Date | Relationship to LRRRLRRL | Physical trace |
|---|---|---|---|---|
| [1,206,673](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=1206673&fields=1023) | yolandalml | 2020-05-08 | Same order up to reflection and phase | [CSV](data/period-564/1206673.csv) |
| [2,494,062](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=2494062&fields=1023) | Wicmage | 2020-05-25 | Same drawing, different order | [CSV](data/period-564/2494062.csv) |
| [3,960,430](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=3960430&fields=1023) | biketor | 2020-05-31 | Different drawing with the same visit histogram | [CSV](data/period-564/3960430.csv) |
| [11,346,321](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=11346321&fields=1023) | yolandalml | 2020-08-26 | Second order on that different drawing | [CSV](data/period-564/11346321.csv) |

The [28 November 2026 map](https://langtonsant.es/downloads/db/510M.csv.gz) assigns 747 rules to descriptor 18,992 and 768 to 19,347. They have period 564, absolute drift components 4 and 4, and signed winding +36 and −36 respectively. This comparison is confined to those two groups. A separate check of the four period-564 replays with that drift magnitude already in the atlas coverage table finds two other drawings of 28 and 104 edges per spatial repeat. Their absolute windings are 2 and 68. [Numbered records](data/period-564/live.json) · [Archived replays](data/shape-review/spatial-replays.csv.gz) · [Survey and alignment](METHODS.md#the-80-edge-drawing)

The v1.9.0 plates bring the illustrated total to 43 of the 45 primitive short-rule Field Atlas proofs. The remaining two are [LLLLRRLR](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLLLRRLR) and [LLLLRLRR](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLLLRLRR).

## Period 922

[Tim McNamara’s board recheck](https://github.com/timClicks/turmite-autoresearch/blob/a9dfa4db41fd804621538207b652c955bd8db982/experiments/archive/2026-10-late-highway-board-check/results/recheck/RRRRLLRL.csv#L2) for `RRRRLLRL` gives the same period and path onset as the reflected eight-letter replay. The [Field Atlas certificate](https://github.com/lcww1/turmite-field-atlas/blob/418d722c3c4c8c0fc264b9e171241bf27ced81c0/data/short-sweep/highways.csv#L43) and [all 922 departures](https://github.com/lcww1/turmite-field-atlas/blob/418d722c3c4c8c0fc264b9e171241bf27ced81c0/data/short-sweep/periods.csv#L9194-L10115) agree with the literal `LLLLRRLR` trace. Its doubled spelling is credited as a repetition and was separately replayed. The [volunteer entries](data/period-922/live.json) for 176 and 45,232 had no assigned highway at 100 million moves. Both the drawing and the ordered traversal have earlier records.

This brings the illustrated count to 44 of 45 Field Atlas short-rule proofs. The final case awaiting a plate is `LLLLRLRR`.

## Period 996

[Tim McNamara’s board recheck](https://github.com/timClicks/turmite-autoresearch/blob/a9dfa4db41fd804621538207b652c955bd8db982/experiments/active/2026-11-late-highway-1e8-board-check/results/recheck_65536/RRRRLRLL.csv#L2) for `RRRRLRLL` gives the same period and path onset as the reflected eight-letter replay. The [archived mirrored cycle](https://github.com/timClicks/turmite-autoresearch/blob/a9dfa4db41fd804621538207b652c955bd8db982/experiments/archive/2026-10-highway-preconditions/results/seeds.tsv#L558) matches after exchanging L and R and starting at zero-based phase 710. The [historical sweep](data/coverage/evidence/historical-reports.csv#L24) also reports the highway. The [Field Atlas certificate](https://github.com/lcww1/turmite-field-atlas/blob/418d722c3c4c8c0fc264b9e171241bf27ced81c0/data/short-sweep/highways.csv#L39) and [all 996 departures](https://github.com/lcww1/turmite-field-atlas/blob/418d722c3c4c8c0fc264b9e171241bf27ced81c0/data/short-sweep/periods.csv#L7442-L8437) agree with the literal `LLLLRLRR` trace. Its doubled spelling is credited as a repetition and was separately replayed. The [volunteer entries](data/period-996/live.json) for 208 and 53,456 had no assigned highway at 100 million moves. Both the drawing and the ordered traversal have earlier records.

All 45 primitive short highways in the original Field Atlas survey have [illustrated records](catalogue/short-proof-index.md). The six additional repeated spellings through length eight have separate rule cards.

**Earlier traversal.** On 7 December 2020, pain recorded [volunteer rule 17,772,335](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=17772335&fields=1023). It has 25 letters. We recovered its first repeating path at move 103,075,665. Reflect the turns and start at zero-based phase 242 of its [first full-event cycle](data/period-996/earlier.csv) to match every turn of `LLLLRLRR`. This longer rule demonstrates prior occurrence of the traversal. Its onset belongs to that word alone.

In the [November 2026 map](https://langtonsant.es/downloads/db/510M.csv.gz), 37 rules had a descriptor with period 996, drift magnitudes (4, 4) and absolute winding 95. Four more reported three times those quantities. Of these [41 blank replays](data/period-996/comparisons.csv), 32 match the order, all with the same drawing. The other nine have different drawings. The [map extracts](data/period-996/maps.json) and [descriptor and histogram matches](data/period-996/dumps.json) identify the inputs. These counts are confined to that screen.

## Lengths 17 and 18

The ordinary 900- and 956-move **blank-start determinations** and their **ordered traversals** appear new within this review. Both use the earlier [20-edge drawing](https://lcww1.github.io/turmite-highway-atlas/shapes/91bc7006e78512e53b53.html#single-right) seen under [volunteer rule 11](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=11&fields=1023) in 2019. The 478-move seeded comparison comes from the [SingleRight proof](METHODS.md#finite-seeds-for-the-single-right-family).

The numbered records for [98,303](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=98303&fields=1023) and [196,607](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=196607&fields=1023) show ID 0 at 100 million moves. All three dated assignment maps agree. On 12 December 2026 we checked 1,131,111 descriptors and 3,133,633 histogram rows from the [volunteer downloads](https://langtonsant.es/downloads.php?lang=en). For each positive integer multiplier we required the corresponding multiple of period, both drift magnitudes and absolute winding (204 or 218). Neither result had a candidate. The atlas replay samples and [McNamara’s turn archive](https://github.com/timClicks/turmite-autoresearch/blob/a9dfa4db41fd804621538207b652c955bd8db982/experiments/archive/2026-10-highway-preconditions/results/seeds.tsv) yielded no matching cycle. This is a bounded priority assessment. [Checked records and digests](data/single-right/extended/certificates.json)

## Nine-letter reports

[Tim McNamara’s larger-board rechecks](https://github.com/timClicks/turmite-autoresearch/tree/a9dfa4db41fd804621538207b652c955bd8db982/experiments/archive/2026-10-late-highway-board-check/results/recheck) report the seven mirrored nine-letter rules. The [proof sheet](https://lcww1.github.io/turmite-highway-atlas/nine.html) links each source row and its offline copy. The fixed conversion exchanges every L and R and negates both components of the published displacement to account for reflection and the vertical-axis convention. Periods and completed path-onset counts agree without adjustment.

The prior data establish rule reports. The board rows contain no physical period trace. The seven propagation checks, exact heading and full-event clocks and physical traces are supplied here. The [certificate table](data/nine/certificates.csv) records the two geometry identifiers for further comparisons. This release makes no novelty claim for their shapes or turn orders.

## The 36-edge drawing

**The drawing and period 488.** MrCamoga recorded [volunteer 455](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=455&fields=1023) on 19 April 2019. The whole-word mirror of `LLLRRRLLL` also has [McNamara’s rectangle certificate](https://github.com/timClicks/turmite-autoresearch/blob/a9dfa4db41fd804621538207b652c955bd8db982/experiments/archive/2026-10-highway-decider/results/decide_all.csv#L447). His [published turn sequence](https://github.com/timClicks/turmite-autoresearch/blob/a9dfa4db41fd804621538207b652c955bd8db982/experiments/archive/2026-10-highway-preconditions/results/seeds.tsv#L69) matches after swapping L and R and beginning at zero-based phase 309 of our full-event trace.

**The nine-letter period 484.** McNamara’s [larger-board recheck](https://github.com/timClicks/turmite-autoresearch/blob/a9dfa4db41fd804621538207b652c955bd8db982/experiments/archive/2026-10-late-highway-board-check/results/recheck/RRRRLRLLR.csv#L2) reports the mirror of `LLLLRLRRL`, including its correct path onset at 61,403,828,133. [Volunteer 303](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=303&fields=1023) had no assigned highway after 100 million moves. The physical cycle was [archived here in v1.13.0](https://github.com/lcww1/turmite-highway-atlas/blob/v1.13.0/data/nine/LLLLRLRRL/trace.csv). This distinguishes the first trace located in this review from the earlier rule determination.

**A different period 484.** On 4 August 2023 MrCamoga reported [volunteer 210,657,071](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=210657071&fields=1023). The [recovered physical trace](data/period-484/210657071/trace.csv) gives the same drawing and period, with a different order. We screened the numbered assignments for matching period, drift magnitudes and absolute winding, including common integer multiples. For the nine-letter 484-move order the repeated literal word must supply the departure prefix `LLLLRLRRLLLLLRLRRL` or its mirror. No compatible assignment survived in the June 2023 map and only 210,657,071 survived in each of the September and November 2026 maps. The prefix test is necessary and can admit a different order. [Descriptor candidates](data/period-484/LLLLRLRRL-descriptors.json) · [Map rows and compatible words](data/period-484/maps.json) · [Verification](METHODS.md#the-36-edge-drawing)

## Period 512

MrCamoga reported [volunteer rule 362](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=362&fields=1023) on 22 April 2019. Its word is exactly `LRLRLRRLR`. The [saved record](data/period-512/certificate.json) was retrieved on 12 December 2026. The live page returned HTTP 521 on 13 December. Its 46,629,180 iterations are a search clock. The path onset is earlier. The signed turn winding is −1. Our independent numbered replay gives the same turn cycle starting at phase 266 of the full-event trace.

[Tim McNamara’s rectangle certificate](https://github.com/timClicks/turmite-autoresearch/blob/a9dfa4db41fd804621538207b652c955bd8db982/experiments/archive/2026-10-highway-decider/results/decide_all.csv#L315) for the mirror `RLRLRLLRL` gives period 512 and the same path onset. The [archived turn sequence](https://github.com/timClicks/turmite-autoresearch/blob/a9dfa4db41fd804621538207b652c955bd8db982/experiments/archive/2026-10-highway-preconditions/results/seeds.tsv#L48) matches after reflection at zero-based phase 73. The drawing and ordered traversal were previously reported. [Offline rectangle row](data/period-512/rectangle.csv)

## Ten-letter reports

Tim McNamara reported all fourteen mirrored rules. The [proof sheet](https://lcww1.github.io/turmite-highway-atlas/ten.html) links each larger-board recheck and a saved copy. Eleven rows are in the [October rechecks](https://github.com/timClicks/turmite-autoresearch/tree/a9dfa4db41fd804621538207b652c955bd8db982/experiments/archive/2026-10-late-highway-board-check/results/recheck) and three in the [November rechecks](https://github.com/timClicks/turmite-autoresearch/tree/a9dfa4db41fd804621538207b652c955bd8db982/experiments/active/2026-11-late-highway-1e8-board-check/results/recheck_65536). The fixed comparison exchanges L and R and negates both displacement components to account for reflection and the vertical-axis convention. All periods and path onsets agree exactly.

The earlier [turn archive](https://github.com/timClicks/turmite-autoresearch/blob/a9dfa4db41fd804621538207b652c955bd8db982/experiments/archive/2026-10-highway-preconditions/results/seeds.tsv#L561-L565) includes three of the mirrored cycles, with periods 362, 392 and 812. [Saved cycles and alignment phases](data/ten/cycles.json)

For `LLLLLLRRRL`, [volunteer 575](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=575&fields=1023) has highway ID 99 in all three [dated assignment maps](data/coverage/evidence/assignments.csv#L576). The live record returned HTTP 521 on 13 December 2026. We used the archived descriptor and replayed the numbered word from blank. Its [ordered turns](data/ten/volunteer-575.json) match after reflection and cyclic phase alignment. This review credits earlier rule reports throughout. A drawing absent from the current index is insufficient evidence of novelty.

## Lengths 19 and 20

The 1,012- and 1,068-move blank-start determinations and their ordered cycles appear new within the sources checked on 13 December 2026. The [20-edge drawing](https://lcww1.github.io/turmite-highway-atlas/shapes/91bc7006e78512e53b53.html#single-right) was reported under [volunteer 11](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=11&fields=1023) in 2019. The 534-move example is an instance of the earlier [balanced seed theorem](METHODS.md#finite-seeds-for-the-single-right-family).

The exact whole-word mirrors are numbered [393,215](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=393215&fields=1023) and [786,431](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=786431&fields=1023). Both live pages returned HTTP 521. The maps of 27 June 2023, 24 September 2026 and 28 November 2026 give ID 0 on both lines. This records a lack of an assigned highway in those releases. No live search depth is inferred.

The [previously downloaded volunteer data](https://langtonsant.es/downloads.php?lang=en) comprise 1,131,111 descriptors and 3,133,633 histogram rows. No row has the required period, absolute drift (2, 2) and absolute winding (232 or 246), even allowing a common positive integer multiplier. Neither the archived shape-review samples nor [McNamara’s turn archive](https://github.com/timClicks/turmite-autoresearch/blob/a9dfa4db41fd804621538207b652c955bd8db982/experiments/archive/2026-10-highway-preconditions/results/seeds.tsv) matched the new cycles after phase and reflection normalisation. The [review records and file digests](data/single-right/extended/certificates.json) give the scope of this comparison. No universal priority claim follows.

## Eleven-letter reports

All four rules were reported by the [Langton’s Ant Project](https://langtonsant.es/downloads.php?lang=en). Its live numbered pages returned HTTP 521 on 13 December 2026. We used the matching assignments of 27 June 2023, 24 September 2026 and 28 November 2026 with the [archived highway descriptors](data/coverage/evidence/descriptors.csv). The [certificate table](data/eleven/certificates.csv) links the individual records. The turn sequences are fresh reconstructions. The assignments themselves establish earlier rule reports.

| L-first word | Number and archived map row | Highway ID | Period |
|---|---:|---:|---:|
| LLLRRLRLRLR | [1,368](data/coverage/evidence/assignments.csv#L1369) | 168 | 236 |
| LLRLLLRLLLL | [1,979](data/coverage/evidence/assignments.csv#L1980) | 230 | 276 |
| LLLLRLRLRLL | [1,711](data/coverage/evidence/assignments.csv#L1712) | 215 | 380 |
| LLLLLLLRRRL | [1,151](data/coverage/evidence/assignments.csv#L1152) | 145 | 620 |

The first two have the 20-edge drawing of `LLRL`. The third matches the 24-edge drawing of `LLLRL`. The last has the same 32-edge drawing as the [268-move example in Tim McNamara’s archive](https://github.com/timClicks/turmite-autoresearch/blob/a9dfa4db41fd804621538207b652c955bd8db982/experiments/archive/2026-10-highway-preconditions/results/seeds.tsv#L60). The equality checks compare repeating edge sets independently of order. [Saved comparison](data/eleven/earlier-268.json)

## Period 1772

**Rule.** [Tim McNamara’s larger-board recheck](https://github.com/timClicks/turmite-autoresearch/blob/a9dfa4db41fd804621538207b652c955bd8db982/experiments/archive/2026-10-late-highway-board-check/results/recheck/RRRRRLRLLR.csv#L2) reports the mirror `RRRRRLRLLR` at the same path onset. The assignment maps give ID 0 for [volunteer 607](data/coverage/evidence/assignments.csv#L608). The rule determination predates this atlas.

**Drawing and traversal.** The 36-edge drawing occurs under [volunteer 455](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=455&fields=1023) in April 2019. The first archive of the 1,772-move order located in this review is the [v1.16.0 period trace](https://github.com/lcww1/turmite-highway-atlas/blob/v1.16.0/data/ten/LLLLLRLRRL/trace.csv). We compared the reviewed turn archive, existing shape samples and the volunteer descriptors, including integer multiples of period, drift and winding. The required sequence of turns by departure count has 31 letters. Among all L-first words through length 16, only `LLLLLRLRRL` supplies that sequence.

**A different 1,772-move order.** The matching descriptor, ID 860502, has one assigned example in the September and November 2026 maps and none in the June 2023 map. [Volunteer 363,340,096](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=363340096&fields=1023) has absolute drift (6, 6) and signed winding −221, as does the atlas example. Its [replayed trace](data/period-1772/363340096/trace.csv) has a different departure histogram and covers 24 edges per spatial repeat. The map assignments and [descriptor and histogram records](data/period-1772/review.json) support this comparison. The 29-letter word is outside the bounded catalogue.

## Lengths 21 and 22

Both rules use the [20-edge drawing](https://lcww1.github.io/turmite-highway-atlas/shapes/91bc7006e78512e53b53.html#single-right) reported under volunteer 11 in 2019. The live records returned HTTP 521 on 13 December 2026. We relied on the archived [Langton’s Ant Project downloads](https://langtonsant.es/downloads.php?lang=en), the existing replay collections and [McNamara’s archived turn sequences](https://github.com/timClicks/turmite-autoresearch/blob/a9dfa4db41fd804621538207b652c955bd8db982/experiments/archive/2026-10-highway-preconditions/results/seeds.tsv). [Saved review data and digests](data/single-right/extended/certificates.json)

**Length 21 was reported earlier.** The exact whole-word mirror is [volunteer 1,572,863](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=1572863&fields=1023). The maps dated 27 June 2023, 24 September 2026 and 28 November 2026 all assign ID 22,704. Its descriptor has period 1,124, absolute drift (2, 2) and winding +260. The numbered replay at move 18,152,100 gives the mirrored turn sequence at phase 73 of the atlas trace. Its signed departure histogram agrees with histogram row ID 38,576. This is a reconstruction of the earlier rule, with credited prior determination and order. The public records used here do not establish the onset clocks.

**Length 22 has an earlier TurmiteLean entry.** See [the revised priority note](#related-turmitelean-evidence). [Volunteer 3,145,727](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=3145727&fields=1023) has ID 0 in all three maps. No descriptor or histogram row matched period 1,180, both drift magnitudes 2 and absolute winding 274, even allowing common positive integer multiples. We found no matching ordered cycle in the reviewed turn collections. That search was limited to the cited collections. The 590-move seeded example instantiates the [earlier balanced theorem](METHODS.md#finite-seeds-for-the-single-right-family).

## Thirteen-letter reports

All 303 determinations credit Langton’s Ant Project volunteers. The [assignments](data/coverage/evidence/assignments.csv) agree for each rule across June 2023, September 2026 and November 2026. Join each [certificate](data/thirteen/certificates.csv) to its assignment by number and its [descriptor](data/coverage/evidence/descriptors.csv) by highway ID. Exact signed drifts, onsets, physical traces and numbered turn sequences come from these new blank replays. The 98 drawings and 257 traversals are distinct within this batch. Their counts make no claim of historical novelty.

## The 32-edge drawing

Langton’s Ant Project assigns [339](data/coverage/evidence/assignments.csv#L340), [6,483](data/coverage/evidence/assignments.csv#L6484) and [1,151](data/coverage/evidence/assignments.csv#L1152) to highway IDs 43, 465 and 145 respectively in all three dated maps. Each is the whole-word mirror. All three rules and the drawing have prior evidence.

Tim McNamara’s [268-move cycle](https://github.com/timClicks/turmite-autoresearch/blob/a9dfa4db41fd804621538207b652c955bd8db982/experiments/archive/2026-10-highway-preconditions/results/seeds.tsv#L60) matches the ordered walk of LLRRLRLRL after reflection and a phase shift of 233. His [rectangle certificate](https://github.com/timClicks/turmite-autoresearch/blob/a9dfa4db41fd804621538207b652c955bd8db982/experiments/archive/2026-10-highway-decider/results/decide_all.csv#L393) supplies the witness clock. The earliest exact orders located here for 620 and 288 moves are the [v1.18.0 replay](data/eleven/LLLLLLLRRRL/trace.csv) and the [v1.21.0 replay](data/thirteen/evidence.zip). A descriptor by itself cannot identify the order.

## Lengths 23 and 24

The [20-edge drawing](https://lcww1.github.io/turmite-highway-atlas/shapes/91bc7006e78512e53b53.html#single-right) was reported under volunteer 11 in 2019. The [revised priority note](#related-turmitelean-evidence) credits the earlier TurmiteLean entries for both periods and turn orders. The length-24 finite seed instantiates the earlier balanced theorem.

The whole-word mirrors are [6,291,455](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=6291455&fields=1023) and [12,582,911](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=12582911&fields=1023). Both had ID 0 in the June 2023, September 2026 and November 2026 assignment maps. The live pages returned HTTP 521 on 13 December 2026. The [recorded checks](data/single-right/extended/certificates.json) use the archived [volunteer data](https://langtonsant.es/downloads.php?lang=en).

The descriptor and histogram files contain no compatible period, drift magnitudes and absolute winding, including integer multiples. For lengths 23 and 24 the required tuples are (1,236, 2, 2, 288) and (1,292, 2, 2, 302). We also compared ordered cycles with the [archived replays](data/shape-review/) and [McNamara’s turn sequences](https://github.com/timClicks/turmite-autoresearch/blob/a9dfa4db41fd804621538207b652c955bd8db982/experiments/archive/2026-10-highway-preconditions/results/seeds.tsv). These searches bound the priority claim.

## Fourteen-letter reports

All 619 rules credit Langton’s Ant Project and its volunteers. For every numbered word, the [June 2023, September 2026 and November 2026 assignments](data/coverage/evidence/assignments.csv) agree. The numbers lead to 484 distinct [highway IDs](data/coverage/evidence/descriptors.csv). Those are source labels. The [replays](data/fourteen/certificates.csv) independently give 177 undirected drawings and 492 ordered traversals within the batch. No historical novelty follows from these counts.

The source supplies period, sorted absolute drift components and signed winding for the numbered word. The computations recover the physical signed drift, exact onsets and literal turn order. [Pilot and verification procedure](METHODS.md#fourteen-letter-pilot)

## The 72 thirteen-letter drawings

All 109 rule determinations credit Langton’s Ant Project. Their numbers and highway IDs agree across the [three assignment maps](data/coverage/evidence/assignments.csv). The [v1.21.0 proof sheet](data/thirteen/certificates.csv) records their exact onsets and ordered walks.

We compared the cycles with [McNamara’s earlier seed table](https://github.com/timClicks/turmite-autoresearch/blob/a9dfa4db41fd804621538207b652c955bd8db982/experiments/archive/2026-10-highway-preconditions/results/seeds.tsv) and the [archived volunteer replays](data/shape-review/). The [comparison table](data/expansion-13/witnesses.csv) has 53 McNamara entries covering 29 drawings, plus 116 replay entries, bringing the total to 34 drawings with separate evidence. Across the 105 traversal classes, 13 have an earlier matching order in the seed table. The other 92 are labelled by their atlas archive date. For the remaining 38 drawings the review found no separate earlier cycle. Their historical priority remains open. An earlier rule descriptor alone cannot establish an ordered geometric match.

The [membership CSV](data/expansion-13/members.csv) points to the comparison table by line including the header. The latter points to the original TSV or decompressed CSV by the same convention. The separate fourteen-letter sheet supplies additional comparisons without changing these priority judgements.

## Lengths 25 and 26

The [revised priority note](#related-turmitelean-evidence) credits both orders and periods to the earlier TurmiteLean entries. The [20-edge drawing](https://lcww1.github.io/turmite-highway-atlas/shapes/91bc7006e78512e53b53.html#single-right) has been reported since 2019. The 702-move finite seed instantiates the existing balanced theorem.

The exact whole-word mirrors had prior finite searches by MrCamoga. We checked the live Langton’s Ant Project records on 14 December 2026.

| Length | Volunteer rule | Recorded date | Iterations | Highway ID |
|---|---|---|---:|---:|
| 25 | [25,165,823](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=25165823&fields=1023) | 6 February 2021 | 133,333,336 | 0 |
| 26 | [50,331,647](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=50331647&fields=1023) | 28 January 2022 | 133,333,336 | 0 |

Both records have period zero and both searches end before path onset. All three assignment maps from June 2023, September 2026 and November 2026 also give ID 0. The descriptor and histogram archives contain no compatible period, absolute drift and absolute winding tuples, including integer multiples of (1348, 2, 2, 316) and (1404, 2, 2, 330). No matching ordered cycle was found in [the archived replays](data/shape-review/) or [McNamara’s seed table](https://github.com/timClicks/turmite-autoresearch/blob/a9dfa4db41fd804621538207b652c955bd8db982/experiments/archive/2026-10-highway-preconditions/results/seeds.tsv). [Review records](data/single-right/extended/certificates.json) · [Methods](METHODS.md#lengths-25-and-26)

## Fifteen-letter reports

Langton’s Ant Project volunteers reported all 1,174 cases. The [maps](data/coverage/evidence/assignments.csv) of June 2023, September 2026 and November 2026 agree on every assignment. Join the [replays](data/fifteen/certificates.csv) to the [815 distinct source IDs](data/coverage/evidence/descriptors.csv) by highway ID. The 284 edge sets and 863 ordered traversals are counts within this sheet. They carry no priority claim.

The two largest cases are the whole-word mirrors of [31,819](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=31819&fields=1023), highway 1662, and [32,459](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=32459&fields=1023), highway 1684. We checked their reported periods, absolute drifts and winding against the numbered walks. The signed coordinates, exact clocks and edge maps come from the literal blank runs. [Compact records and verification](METHODS.md#reading-a-long-trace)

## The 111 fourteen-letter drawings

Langton’s Ant Project reported all 132 determinations. The [v1.24.0 replay sheet](data/fourteen/certificates.csv) supplies exact physical periods and onsets. All three dated maps give each word the same assigned ID.

We found separate evidence for **19 drawings** and seven of the 128 ordered traversals. The [34 comparison records](data/expansion-14/witnesses.csv) include 15 turn strings from [McNamara’s seed table](https://github.com/timClicks/turmite-autoresearch/blob/a9dfa4db41fd804621538207b652c955bd8db982/experiments/archive/2026-10-highway-preconditions/results/seeds.tsv), 16 from [archived volunteer replays](data/shape-review/) and three from earlier [nine-letter](data/nine/certificates.csv) and [ten-letter](data/ten/certificates.csv) proof sheets. [Membership lines](data/expansion-14/members.csv) refer to that table. Upstream line numbers count the header as line one.

For the other 92 drawings historical priority remains open. The v1.24.0 label identifies an archived record and makes no claim of discovery. The comparisons with the subsequent fifteen-letter proof sheet are presented separately.

## Lengths 27 and 28

The [earlier entrance table](https://github.com/lcww1/turmite-lean/blob/680978aa1eb5c1302b06b6823dc2336b4a92fb29/docs/single_right_blank_data/entrances.csv) gives the periods, signed drifts and both triples at lengths 27 and 28. These triples determine the cyclic orders. The atlas supplies independent physical replays and exact onsets. Both share the [earlier 20-edge drawing](https://lcww1.github.io/turmite-highway-atlas/shapes/91bc7006e78512e53b53.html#single-right). The 758-move seeded walk is an instance of the earlier balanced theorem.

Langton’s Ant Project records finite searches of the exact whole-word mirrors. Both live entries checked on 14 December 2026 gave ID 0 and period 0. The reported endpoints precede the observed path onsets.

| Length | Volunteer rule | Contributor | Date | Iterations |
|---|---|---|---|---:|
| 27 | [100,663,295](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=100663295&fields=1023) | Wicmage | 2 August 2022 | 120,000,240 |
| 28 | [201,326,591](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=201326591&fields=1023) | Juli29 | 28 June 2023 | 120,000,000 |

All three dated maps assign the length-27 mirror ID 0. The June 2023 map ends at row 200,000,000 and does not cover the length-28 mirror. The September and November 2026 maps both assign it ID 0. The [review records](data/single-right/extended/certificates.json) include this distinction and the earlier map digest. The v1.29.0 records also correct the length-25 and length-26 review dates to 14 December 2026, consistent with their saved source checks.

There are no compatible period, absolute drift and absolute winding tuples in the descriptor or histogram files, including integer multiples of (1460, 2, 2, 344) and (1516, 2, 2, 358). The [archived volunteer turns](data/shape-review/) and [McNamara cycles](https://github.com/timClicks/turmite-autoresearch/blob/a9dfa4db41fd804621538207b652c955bd8db982/experiments/archive/2026-10-highway-preconditions/results/seeds.tsv) contain no matching orders. [Verification](METHODS.md#lengths-27-and-28)

### Related TurmiteLean evidence

The [entrance ledger](https://github.com/lcww1/turmite-lean/blob/680978aa1eb5c1302b06b6823dc2336b4a92fb29/docs/single_right_blank_data/entrances.csv) in lcww1/turmite-lean was published with the [13 December research draft](https://github.com/lcww1/turmite-lean/pull/1) before the atlas releases for lengths 22–28. This supersedes the earlier priority assessments for 22–26. Both block triples, the phase at the reported time and the drift agree with the atlas replays. The archived copy has SHA-256 `53af58efc75b3bdcbeccdc1ecd2f1c3a5f246989b2f9c331752ad3847a835bc8`.

The draft includes a [length-27 theorem from blank](https://github.com/lcww1/turmite-lean/blob/199f05bdafdbfa1d394fc09fb5afe79b355bbbcd/TurmiteLean/Highways/SingleRight/Checked27.lean). Lengths 28 and 236 remain on its [608-length list](https://github.com/lcww1/turmite-lean/blob/199f05bdafdbfa1d394fc09fb5afe79b355bbbcd/docs/single_right_finite_data/outstanding.csv). The new length-236 replay used the recorded step as a sufficient witness. The exact onsets at all three lengths were computed independently. [Reproduction](METHODS.md#the-wider-split-search-and-length-236)

## Sixteen-letter report sheet

Each of the [2,219 certificates](data/sixteen/certificates.csv) records a Langton’s Ant Project number, highway ID and spelling. The [three assignment snapshots](data/coverage/evidence/assignments.csv) agree in every case. The [descriptors](data/coverage/evidence/descriptors.csv) supply period, unsigned drift components and winding. We recovered signed coordinates, onset clocks, propagation, drawings and traversal orders by replay. All these rule outcomes were already reported. An unmatched drawing in this sheet alone does not establish historical priority.

The [long walk](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=64587&fields=1023) is highway 2749. Its numbered spelling is the reflection of the L-first atlas spelling. See the [physical evidence](data/sixteen/evidence.zip) and [verification method](METHODS.md#sixteen-letter-pilot).

## The 154 fifteen-letter drawings

The [membership table](data/expansion-15/members.csv) includes every fifteen-letter report whose drawing was missing in v1.30.0. All 174 outcomes credit Langton’s Ant Project volunteers. The [v1.27.0 replay](https://github.com/lcww1/turmite-highway-atlas/blob/v1.27.0/data/fifteen/certificates.csv) established the clocks and traversals. The companion at length sixteen first appeared in [v1.30.0](https://github.com/lcww1/turmite-highway-atlas/blob/v1.30.0/data/sixteen/certificates.csv).

Our [455 comparison rows](data/expansion-15/witnesses.csv) comprise 13 cycles from [Tim McNamara’s pinned seeds](https://github.com/timClicks/turmite-autoresearch/blob/a9dfa4db41fd804621538207b652c955bd8db982/experiments/archive/2026-10-highway-preconditions/results/seeds.tsv), 439 from the [archived volunteer samples](data/shape-review), two from the [ten-letter replays](data/ten/certificates.csv) and one from the [sweep](data/sweep/certificates.csv). Line numbers include the header and refer to decompressed data. Several records can describe the same cycle. There are separate earlier witnesses for 25 drawings and one of the 172 orders. For the other 129 drawings and the sixteen-letter companion, historical priority remains open. The later sixteen-letter comparisons are displayed separately.

## Three single-right exceptions

We credit the [TurmiteLean classification draft](https://github.com/lcww1/turmite-lean/pull/1) for the exceptional rules, clocks, periods and 29-right-turn mechanism. The [original report](https://github.com/lcww1/turmite-lean/blob/199f05bdafdbfa1d394fc09fb5afe79b355bbbcd/docs/single_right_blank.md) supplies the [entrances](https://github.com/lcww1/turmite-lean/blob/199f05bdafdbfa1d394fc09fb5afe79b355bbbcd/docs/single_right_blank_data/entrances.csv), [onsets](https://github.com/lcww1/turmite-lean/blob/199f05bdafdbfa1d394fc09fb5afe79b355bbbcd/docs/single_right_blank_data/exception_onsets.csv) and full physical traces. The files for [65](https://github.com/lcww1/turmite-lean/blob/199f05bdafdbfa1d394fc09fb5afe79b355bbbcd/docs/single_right_blank_data/65.csv), [143](https://github.com/lcww1/turmite-lean/blob/199f05bdafdbfa1d394fc09fb5afe79b355bbbcd/docs/single_right_blank_data/143.csv) and [283](https://github.com/lcww1/turmite-lean/blob/199f05bdafdbfa1d394fc09fb5afe79b355bbbcd/docs/single_right_blank_data/283.csv) agree with independently generated atlas periods. The atlas adds a comparison with the [earlier 24-edge drawing](https://lcww1.github.io/turmite-highway-atlas/shapes/a4f247deee76e60d0f99.html#exceptional), linked plates, onset windows and a length lookup. All three results have earlier sources.

The [formal update](https://github.com/lcww1/turmite-lean/blob/199f05bdafdbfa1d394fc09fb5afe79b355bbbcd/docs/single_right_finite.md), [outstanding list](https://github.com/lcww1/turmite-lean/blob/199f05bdafdbfa1d394fc09fb5afe79b355bbbcd/docs/single_right_finite_data/outstanding.csv) and [Finite.verified](https://github.com/lcww1/turmite-lean/blob/199f05bdafdbfa1d394fc09fb5afe79b355bbbcd/TurmiteLean/Highways/SingleRight/FiniteProgress.lean#L67) fix the proof status in this edition at revision `199f05bd`. Status refers specifically to that draft’s unconditional least-period theorem for the blank orbit. A proof for a supplied entrance or prepared seed addresses a separate claim. See [the three exceptions](https://github.com/lcww1/turmite-lean/blob/199f05bdafdbfa1d394fc09fb5afe79b355bbbcd/TurmiteLean/Highways/SingleRight/Three.lean), [block arithmetic](https://github.com/lcww1/turmite-lean/blob/199f05bdafdbfa1d394fc09fb5afe79b355bbbcd/TurmiteLean/Highways/SingleRight/SecondPattern.lean), [propagation](https://github.com/lcww1/turmite-lean/blob/199f05bdafdbfa1d394fc09fb5afe79b355bbbcd/TurmiteLean/Highways/SingleRight/SecondHighway.lean) and [atlas checks](METHODS.md#three-single-right-exceptions).

## The 224 sixteen-letter drawings

All 249 determinations were reported by Langton’s Ant Project volunteers. Each plate links to the numbered record and the corresponding [v1.30.0 blank-start replay](https://github.com/lcww1/turmite-highway-atlas/blob/v1.30.0/data/sixteen/certificates.csv). An assignment establishes a rule report. Identifying a drawing or traversal also requires geometry or a turn sequence.

The [50 earlier records](data/expansion-16/witnesses.csv) comprise four [McNamara cycles](https://github.com/timClicks/turmite-autoresearch/blob/a9dfa4db41fd804621538207b652c955bd8db982/experiments/archive/2026-10-highway-preconditions/results/seeds.tsv), 44 archived [volunteer examples](data/shape-review), the [nine-letter replay](data/nine/certificates.csv) of LLRLRLRRL and the [Field Atlas follow-up](data/sweep/certificates.csv) for LLRRRLRR. Decompressed line numbers count the header. They establish earlier evidence for ten drawings. None matches a new traversal order. Historical priority remains open for the other 214 drawings and for the 247 orders. The reviewed sources are a finite sample.

## Eight shorter drawings

The ten added cards cover [two nine-letter reports](data/nine/certificates.csv) and [five ten-letter reports](data/ten/certificates.csv) from Tim McNamara, together with [three Field Atlas proofs](data/sweep/certificates.csv). These include the two very late eight-letter records and the eleven-letter period-1,152 highway. The [membership table](data/expansion-short/members.csv) identifies the sheet and exact line of each record. Each card links directly to its source.

The [ten comparison records](data/expansion-short/witnesses.csv) give evidence for four drawings and three orders in the archived McNamara and volunteer samples. The six other drawings have open historical priority. The length-sixteen matches for LLRLRLRRL and LLRRRLRR are later examples of those drawings. All ten rule outcomes were previously reported.

## The 24-edge family

The original [five-letter record](rules/05/LLLRL.md) credits Tim McNamara’s earlier report of the reflected blank start. The period, path and 24-edge drawing were already in the atlas. The [second block](https://github.com/lcww1/turmite-lean/blob/199f05bdafdbfa1d394fc09fb5afe79b355bbbcd/TurmiteLean/Highways/SingleRight/SecondPattern.lean), [propagation and least-period proof](https://github.com/lcww1/turmite-lean/blob/199f05bdafdbfa1d394fc09fb5afe79b355bbbcd/TurmiteLean/Highways/SingleRight/SecondHighway.lean) and the finite-seed existence statement for every length from five are due to TurmiteLean. The [classification](https://github.com/lcww1/turmite-lean/blob/199f05bdafdbfa1d394fc09fb5afe79b355bbbcd/docs/single_right_finite.md) concerns blank starts from seven onwards.

The [atlas study](FAMILY24.md) connects the observed five-letter entrance to the second block, supplies the four representatives, reduces the geometry to 33 cases and counts the traversal orders in the construction. The atlas proofs in [Orders.lean](data/family-24/Orders.lean) and [Geometry.lean](data/family-24/Geometry.lean) formalise the count and the drawing for every admissible split using the upstream seeded result. No claim of historical priority is made for the deductions. The [unconditional entrance proof](data/family-24/blank) uses the compressed machine and the finite observation theorem at [56b2de76](https://github.com/lcww1/turmite-lean/tree/56b2de7639d43bfc49d7fc929bc225a9afd0a76f). The endpoint comparisons used Golly 5.0 RuleLoader and TurmiteCore on the finite states provided with the study.

## The 50th short highway and the prepared-start family

The [Field Atlas replication](https://github.com/lcww1/turmite-field-atlas/tree/903c2f787572c5910269fe02a933e511c33c0910/data/short-sweep/replication) supplies the new trajectory, exact period, onset comparisons, continuation and three square exclusions. The [formal proofs](https://github.com/lcww1/turmite-lean/tree/311e11f12348f532ba13474dce2472d72ba96df5/studies/short-sweep) give the hypotheses for the late highway and identify the two squares checked in Lean from blank. [In the related inventory](data/sweep/inventory/Giants.md), the 17-letter highway confirms an earlier volunteer report.

Gajardo, Lutfalla and Rao discuss `LLRLRRLL` among candidates for infinitely many highways in [*Ants on the highway*, p. 8](https://arxiv.org/pdf/2409.10124#page=8). Their construction concerns `LLRLRL`. The [new construction](data/sweep/seeded/) counts forward cyclic turn orders, allowing different finite starting grids.

The [single-right crosswalk](https://github.com/lcww1/turmite-lean/tree/311e11f12348f532ba13474dce2472d72ba96df5/studies/short-sweep/classification) pins both checked batches and the baseline. Its [source check](https://github.com/lcww1/turmite-lean/tree/311e11f12348f532ba13474dce2472d72ba96df5/studies/short-sweep/classification/reconcile.py) recovers the outstanding rows. The earlier 608-row list is preserved so that the reduction can be audited.

## Blank-start traversal orders

The [new screening run](SELECTION.md) uses the four orders from [v1.35.0](https://github.com/lcww1/turmite-highway-atlas/tree/v1.35.0/data/family-24) and the exact [single-right block](https://github.com/lcww1/turmite-lean/blob/199f05bdafdbfa1d394fc09fb5afe79b355bbbcd/TurmiteLean/Highways/SingleRight/SecondPattern.lean). The [classification proof](https://github.com/lcww1/turmite-lean/blob/56b2de7639d43bfc49d7fc929bc225a9afd0a76f/docs/single_right_classification.md) covers the three longer single-right exceptions and the infinite tail. The single-right replays use the [earlier stopping counts](data/single-right/extended/entrances.csv). The length-five theorem and prior attribution remain [as recorded](FAMILY24.md).

The [longer rules](data/family-24/selection/rules.csv) are atlas determinations. They appear new within the reviewed material. The 24-edge drawing and all four seeded traversal orders were already known. None of the 144 [volunteer records](data/period-332/volunteer-records.csv) retained for the corresponding period, drift and winding has the required opening, in either orientation. Neither does any of the 566 rules in [McNamara’s pinned seed table](https://github.com/timClicks/turmite-autoresearch/blob/a9dfa4db41fd804621538207b652c955bd8db982/experiments/archive/2026-10-highway-preconditions/results/seeds.tsv). These are bounded source comparisons. They establish no claim of worldwide priority.

## Departure counts and larger orders

The [multiplicity study](MULTIPLICITY.md) uses the [geometric walk](data/family-24/Geometry.lean) and the same [pinned upstream construction](https://github.com/lcww1/turmite-lean/blob/199f05bdafdbfa1d394fc09fb5afe79b355bbbcd/TurmiteLean/Highways/SingleRight/SecondHighway.lean). The four intervention cases start from the [v1.39.0 blank words](https://github.com/lcww1/turmite-highway-atlas/blob/v1.39.0/SELECTION.md). The [larger controls](data/single-right/exceptions/certificates.csv) also predate this search.

The [five fixed rules](data/family-24/multiplicity/rules.csv) and their particular orders from blank are atlas determinations. Their cyclic traversal identifiers are absent from the [main index](data/shape-members.csv), the [132-walk study](data/family-24/walks.csv) and the [three original exceptions](data/single-right/exceptions/certificates.csv). The 24-edge drawing and the finite-seed construction were already known. These comparisons establish novelty within the reviewed atlas records. Worldwide priority is unassessed.

## Prescribed traversal orders

The [blank proofs and construction](REALISATION.md) extend the [v1.40.0 examples](https://github.com/lcww1/turmite-highway-atlas/blob/v1.40.0/MULTIPLICITY.md) and the [v1.39.0 search](https://github.com/lcww1/turmite-highway-atlas/blob/v1.39.0/SELECTION.md). The underlying machine, frame semantics, single-right family and leastness proof come from [TurmiteLean at 56b2de76](https://github.com/lcww1/turmite-lean/tree/56b2de7639d43bfc49d7fc929bc225a9afd0a76f/TurmiteLean/Highways/SingleRight). The multi-right checker adapts the packed rows, continuations and [five-letter segment method](data/family-24/blank/).

The [period-412 certificates](data/family-24/realisation/six.csv) are atlas determinations. Their blank orders are new to this study relative to the earlier [132 walks](data/family-24/walks.csv) and the period-332 and larger examples above. The 24-edge drawing and seeded family were already known. The [deliberate constructions](data/family-24/realisation/designs.csv) retain previously known blank orders. These comparisons do not assess worldwide priority.

## Completing the period-412 orders

The [nine additional orders and 116 literal words](PERIOD412.md) were found by this atlas search. Their novelty is assessed relative to [the six earlier orders](https://github.com/lcww1/turmite-highway-atlas/blob/v1.41.0/data/family-24/realisation/six.csv). The seeded traversal family and its drawing were known. The proof uses the [fixed-word replay and finite-history criterion](data/family-24/realisation/), the [order classification](data/family-24/Orders.lean) and the [pinned TurmiteLean project](https://github.com/lcww1/turmite-lean/tree/56b2de7639d43bfc49d7fc929bc225a9afd0a76f). No global priority claim is made.

## Realising the period-492 orders

The [36 orders from blank](PERIOD492.md) are new determinations relative to the [v1.42.0 tables](https://github.com/lcww1/turmite-highway-atlas/tree/v1.42.0/data/family-24). The seeded orders and their 24-edge drawing were already known. The search extends the [three-cell formula](data/family-24/period-412/Readout.lean) using the [finite-history criterion](data/family-24/realisation/Reachability.lean), [order classification](data/family-24/Orders.lean) and [pinned TurmiteLean project](https://github.com/lcww1/turmite-lean/tree/56b2de7639d43bfc49d7fc929bc225a9afd0a76f). The smaller common lengths use the same search, including earlier examples credited in the report. No claim of worldwide priority is made.

## The period-572 orders and the final approach

[The 70 blank-start realisations](PERIOD572.md) and the reduced entrance formulas come from the atlas search and proof project. Novelty here is relative to the [v1.43.0 tables](https://github.com/lcww1/turmite-highway-atlas/tree/v1.43.0/data/family-24). The seeded orders and the 24-edge drawing were already known. The [earlier search](data/family-24/period-492/proposals.csv) already identified 14 orders at 53 letters. The study uses the [three-cell readout](data/family-24/period-412/Readout.lean), [finite-history theorem](data/family-24/realisation/Reachability.lean) and [pinned TurmiteLean sources](https://github.com/lcww1/turmite-lean/tree/56b2de7639d43bfc49d7fc929bc225a9afd0a76f). No worldwide priority claim is made.

## The period-652 orders and controlled preparation

The [120 period-652 orders and the shorter rules at eight](PERIOD652.md) are original blank-grid computations in the atlas project. The [v1.44.0 release](https://github.com/lcww1/turmite-highway-atlas/releases/tag/v1.44.0) is the comparison point. The 24-edge drawing and the seeded existence results were already in the atlas. No global priority claim is made. The external returns needed for a general blank construction remain open.
