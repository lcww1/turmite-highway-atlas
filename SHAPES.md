# Which highway shapes appear to be new?

The [100-billion-move search](FRONTIER.md) adds 118 drawings and 349 orders to the previous illustrated index. Its 406 highways yield 213 drawings and 379 orders. Across all 1,244 frontier rules there are 539 drawings and 1,112 orders. Priority outside the index remains open.

The [ten-billion-move search](FRONTIER.md) adds 124 drawings and 329 orders to the 20 December index. Both December frontier releases together add 257 drawings and 716 orders to the 19 December index. The source review below retains its original scope.

Of the twelve rules in the original table below, **4** have an earlier example of the same ordered traversal. The other **8** draw an earlier footprint with a different traversal. Across the original review of 25 literal blank starts, the corresponding counts are **17** and **8**. The [four additions in v1.8.0](#one-right-turn-in-the-rule) bring the totals to 29 apparently novel determinations, 17 earlier traversals and 12 apparently new traversals. All 29 have earlier drawings.

A **drawing** (or footprint) is the set of unit lattice edges covered by the repeating highway, ignoring how often the ant uses an edge. An **ordered traversal** records every turn in time order. We allow translation, square-grid rotations and reflections, and any starting step within the repeating cycle. Reversing time is a different traversal unless its forward turn sequence independently matches. The drawing excludes the transient path and the background colours.

| Atlas rule | Period (moves) | Drawing | Ordered traversal | Earlier volunteer rule | Its period |
|---|---:|---|---|---|---:|
| [LLRLLLLRLLRLLRRL](rules/16/LLRLLLLRLLRLLRRL.md) | 228 | Earlier footprint | Earlier traversal | [1,598,596](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=1598596&fields=895) | 228 |
| [LLRLLLLRLRLLLRLL](rules/16/LLRLLLLRLRLLLRLL.md) | 268 | Earlier footprint | Earlier traversal | [107,356,804](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=107356804&fields=895) | 268 |
| [LLLLLRLRRLLRR](rules/13/LLLLLRLRRLLRR.md) | 324 | Earlier footprint | Apparently new traversal | [15,688,224](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=15688224&fields=895) | 324 |
| [LLRLLLLRLRL](rules/11/LLRLLLLRLRL.md) | 332 | Earlier footprint | Earlier traversal | [38,412,932](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=38412932&fields=895) | 332 |
| [LLRLLLLLLRLLLR](rules/14/LLRLLLLLLRLLLR.md) | 396 | Earlier footprint | Apparently new traversal | [109,126,148](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=109126148&fields=895) | 396 |
| [LLRLLLLLLLRLLLLR](rules/16/LLRLLLLLLLRLLLLR.md) | 440 | Earlier footprint | Apparently new traversal | [3,530,107](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=3530107&fields=895) | 332 |
| [LLRLLLLRLLRRRL](rules/14/LLRLLLLRLLRRRL.md) | 500 | Earlier footprint | Apparently new traversal | [299,492,219](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=299492219&fields=895) | 500 |
| [LLLRLLRRLRLLLRLR](rules/16/LLLRLLRRLRLLLRLR.md) | 1,440 | Earlier footprint | Apparently new traversal | [1,596,727](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=1596727&fields=895) | 1,440 |
| [LLRLLLLRLLRLRR](rules/14/LLRLLLLRLLRLRR.md) | 1,888 | Earlier footprint | Earlier traversal | [295,619,451](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=295619451&fields=895) | 1,888 |
| [LLRLLLLRLLRLLRRR](rules/16/LLRLLLLRLLRLLRRR.md) | 2,788 | Earlier footprint | Apparently new traversal | [505,246,587](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=505246587&fields=1023) | 980 |
| [LLRLLLLRLLRRRR](rules/14/LLRLLLLRLLRRRR.md) | 6,244 | Earlier footprint | Apparently new traversal | [81,707,899](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=81707899&fields=895) | 6,244 |
| [LLRLLLLRLLRRRRLL](rules/16/LLRLLLLRLLRRRRLL.md) | 35,592 | Earlier footprint | Apparently new traversal | [478,428,292](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=478428292&fields=895) | 35,156 |

## How two rules draw the same highway

![Two aligned drawings of a repeating highway, coloured by the number of times each edge is used. The 440-move rule revisits more edges eight or more times.](data/shape-review/shared-edges.png)

The two strips have the same 74 distinct unit edges per spatial repeat, which runs two cells along each axis. Volunteer rule 3,530,107 traverses them in 332 moves. The atlas rule `LLRLLLLLLLRLLLLR` takes 440. Colour counts passes over an edge in either direction. Seven repeating tiles are shown in a common orientation. [440-move atlas record](rules/16/LLRLLLLLLLRLLLLR.md) · [332-move volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=3530107&fields=895)

The largest period in the table has an earlier drawing too. Volunteer rule 478,428,292 was recorded on 29 August 2026. It advances 68 cells along each axis in 35,156 moves. The atlas rule covers the same 6,605 unit edges per spatial repeat in 35,592 moves. [Atlas record](rules/16/LLRLLLLRLLRRRRLL.md) · [Earlier volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=478428292&fields=895)

## Searches and evidence

**Volunteer records.** We screened 1,131,111 two-dimensional highway descriptors and 3,133,633 signed visit-count histograms from Langton’s Ant Project. We joined the eligible descriptors to the June 2023, September 2026 and November 2026 blank-start maps, the largest of which contains 510 million numbered rules. Every credited example has both a dated source assignment and a fresh blank-start replay certifying its period. The dated sources record the highway assignment. The geometric comparisons were made for this edition. [Langton’s Ant Project downloads](https://langtonsant.es/downloads.php) · [Snapshot digests and search counts](data/shape-review/search.json)

**Order of moves.** A potential match can report any integer multiple of the atlas cycle if its displacement and winding scale accordingly. Both mirror signs were included. We then checked the turns required at each raw departure count on the advancing path. In a copy far beyond the finite transient, that count is fixed by preceding departures within the copy and preceding translated copies. This supplies a necessary opening of the candidate’s periodically repeated rule. For a positive result we compared the actual primitive turn strings under cyclic shift and reflection. Period 1,440 illustrates the distinction. All 712 compatible rules in the November map and 81 additional live entries certified a different traversal. Some have the exact same signed visit-count histogram. [Period-1,440 assessment](rules/16/LLLRLLRRLRLLLRLR.md) · [Ordered-path screening tool](tools/scan_shape_sources.py)

**Drawing.** We projected unit edges onto one repeating spatial strip and reduced it to its shortest lattice translation. We compared complete edge sets under grid symmetries and translations, allowing different periods and travel speeds. A second implementation checks each credited pair in a common spatial repeat of the two paths. Period, winding and the visit-count histogram can all differ for identical drawings. [Comparison code](tools/shape_geometry.py) · [Independent witness checker](tools/verify_shapes.py)

**Other published collections.** We compared 566 explicit cycles in Tim McNamara’s seed table and checked his 4,083-row census, positive rectangle certificates and larger-board rechecks for candidate ordered paths. We also compared all 182 v1.1.0 atlas traces against the reviewed shapes. With Victor Lutfalla’s GL_ant v2 we screened the published rule programs at every background phase, including the single-R family, for ordered-path compatibility. We compared the actual drawings of 379 fixed and parameterized examples (widget parameters 0–32 and single-R family indices through 16). [McNamara’s ordered cycles](https://github.com/timClicks/turmite-autoresearch/blob/a9dfa4db41fd804621538207b652c955bd8db982/experiments/archive/2026-10-highway-preconditions/results/seeds.tsv) · [McNamara’s census](https://github.com/timClicks/turmite-autoresearch/blob/a9dfa4db41fd804621538207b652c955bd8db982/research-outputs/data-papers/rule-census/rule_census.csv) · [Lutfalla’s GL_ant archive](https://zenodo.org/records/15382075) · [Reproduce both source comparisons](tools/check_published_examples.py)

**Search limits.** “Apparently new” means that no earlier example was found in the specified sources. For drawings, the volunteer dumps contain descriptors and visit counts, so they cannot be compared edge for edge without a rule or trace. We replayed additional examples across different periods, including 522 spatially eligible rules of up to 16 letters with reported periods through 20,000 and 536 representatives selected from the 510-million map for the period-2,788 and large diagonal comparisons. This is a sampled footprint search. Earlier unclassified escapes, other finite seeds, longer rules and further parameter values can supply additional examples. The project’s own previous Field Atlas publications are credited as provenance. [Volunteer replay samples](data/shape-review/spatial-replays.csv.gz) · [Earlier project records](SOURCES.md#earlier-public-records-from-this-project)

A search across 3,133,633 volunteer visit histograms found 883 compatible with the P2,788 drawing. Replaying or verifying certified cycles for 3,527 numbered candidates produced one exact match, MrCamoga’s period-980 rule. Its position first repeats at 27,892,664. The atlas rule first repeats at 126,542,106. [Aligned drawings](shapes/74eb28d4998c45a9b509.html#comparison) · [Volunteer turn sequence](data/shape-review/histogram-replays.csv.gz) · [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=505246587&fields=1023)

For the 2,788-move drawing we also tested 6,120 prefix-selected candidate records. We selected numbered rules sharing the first twelve letters or their mirror, with a geometrically eligible displacement and period at most 60,000. [Search details](data/shape-review/search.json) · [Compared cycles](data/shape-review/related-replays.csv.gz)

The v1.1.0 catalogue uses **Earlier rule report** for 3,228 entries where the cited source determines the same blank-start path or its proved family. The separate geometry review covers the 25 apparently novel determinations. The one remaining rule has an earlier escape flag and an unassessed shape.

## Reproduce a comparison

The assessment table identifies the earlier numbered rule, source date, archived map date, certified probe step, and the cyclic alignment for exact traversals. The compressed CSVs contain the actual turns from the volunteer replays. In the replay output, the first number is a certified sample step. The rule cards give the exact onsets of the atlas rules. [All 25 assessments](data/shape-review/assessments.csv) · [Volunteer comparisons](data/shape-review/volunteer-replays.csv.gz)

```sh
python3 tools/verify_shapes.py
c++ -O3 -std=c++17 tools/shape_replay.cpp -o shape_replay
python3 tools/verify_shapes.py --replay ./shape_replay
python3 tools/verify_shapes.py --check-sample
```

## A separate 18-letter result

Volunteer rule 237,387 was recorded as an unclassified escape on 2 February 2020. Its blank-start path has least period 5,664, with the first repeating position at move 2,333,079, pose at 2,333,080 and colour at 2,333,082. Sixteen earlier numbered rules produce the same drawing with different ordered traversals, including MrCamoga’s period-6,864 rule 11,854,536 from 31 August 2020. The 18-letter result is outside the 25-rule tally above. [Original escape record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=237387&fields=895) · [Period-6,864 record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=11854536&fields=1023) · [P5,664 proof fixture](data/shape-review/p5664-witness.zip) · [17 dated comparisons and offline checker](data/shape-review/footprint-witness.zip)

## Short-rule additions in v1.2.0

The 30 new plates include ten footprints and fifteen chronological traversals absent from the earlier edition. All 30 turn cycles have earlier published examples for the same start up to whole-word reflection. [Ten-drawing gallery and per-rule comparison](catalogue/short-highways.md)

## Browse by drawing

The [shape index](catalogue/shapes.md) connects each certified drawing to its ordered traversals and literal rules. The [35,592- and 35,156-move comparison](https://lcww1.github.io/turmite-highway-atlas/shapes/66a75acc868aee19a25b.html#comparison) shows the shared footprint with edge crossing counts and the exact blank-start clocks of both walks.

## The period-332 traversal in v1.5.0

`LLLRL` and its two longer repetitions take 332 moves along a drawing that the earlier atlas covered in 118, 204, 228 or 268 moves. Their shortest spatial repeat contains 24 undirected unit edges. The new trace supplies a fifth order of traversal and brings the atlas to 147 traversals across 65 drawings. The earlier board report already identified the five-letter highway. [Compare the five traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/a4f247deee76e60d0f99.html) · [Ordered-cycle source comparison](SOURCES.md#the-period-332-report-and-drawing)

## The period-340 traversal in v1.6.0

In v1.6.0 seven illustrated rules shared [the LLRL drawing](https://lcww1.github.io/turmite-highway-atlas/shapes/91bc7006e78512e53b53.html#period-340). Each shortest spatial repeat has 20 undirected unit edges and advances one cell along each axis. The five distinct orders of traversal take 78, 340, 372, 384 and 452 moves. The two period-340 plates have different starting phases. Both recover the same primitive turn sequence up to rotation and reflection.

The rule and the drawing have earlier records. The period-340 turn sequence is first archived here among the [sources checked](SOURCES.md#the-period-340-report). This addition leaves the tally of 25 apparently novel rule determinations unchanged. [Seven-letter trace](data/traces/LLLLLRL.csv) · [Fourteen-letter trace](data/traces/LLLLLRLLLLLLRL.csv) · [Rule compatibility test](METHODS.md#the-period-340-highway)

## The 40-edge drawing in v1.7.0

[Compare the aligned strips](https://lcww1.github.io/turmite-highway-atlas/shapes/994738c87b383fce94ca.html#comparison). Each shortest translation advances two cells along each axis and contains 40 undirected edges. In the common strip of 80 edges, the 196-move traversal makes 392 crossings, a 324-move traversal makes 648 and the 880-move traversal makes 880. The diagrams repeat that strip three times for visibility. They show edge use in a common orientation. The linked rule cards retain physical directions.

Only two of the ten verified orders count towards the atlas index. The other eight come from ten numbered rules longer than 16 letters. No L-first word through length 16 can produce those eight orders. [Compatibility test](METHODS.md#the-40-edge-drawing) · [Dated records](data/period-196/earlier.csv)

Even the exact number of passes over each edge can miss differences in order. Rules [202,307,648](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=202307648&fields=1023) and [384,894,911](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=384894911&fields=1023) match on all 80 counts in the alignment shown. Compare their primitive turn words after choosing the lexicographically first rotation across both reflections. They differ at 42 positions, with the first difference at zero-based phase 194. [Rebuild the comparison](tools/drawing_196.py)

## One right turn in the rule

The [20-edge drawing](https://lcww1.github.io/turmite-highway-atlas/shapes/91bc7006e78512e53b53.html#single-right) now groups 16 literal words and 13 ordered traversals. Ten of those traversals occur for the words with a single R immediately before the final L at lengths 7 through 16. Their periods run from 340 to 844 in steps of 56. The other three periods are 78, 372 and 384. The smallest spatial repeat advances one cell along each axis, while each member of the ten-length sequence advances two along each axis.

For the four additions below, a fresh replay of [MrCamoga’s numbered rule 11](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=11&fields=1023) verifies the same infinite edge set. Its 384-turn order is different in all four cases.

| Apparently novel determination | Period | Path onset | Full event | Drift (east, north) |
|---|---:|---:|---:|---|
| [LLLLLLLLLLRL](rules/12/LLLLLLLLLLRL.md) | 620 | 820,662,500 | 820,662,518 | (+2, +2) |
| [LLLLLLLLLLLLRL](rules/14/LLLLLLLLLLLLRL.md) | 732 | 149,068,085 | 149,068,554 | (+2, -2) |
| [LLLLLLLLLLLLLRL](rules/15/LLLLLLLLLLLLLRL.md) | 788 | 841,401,084 | 841,401,379 | (+2, +2) |
| [LLLLLLLLLLLLLLRL](rules/16/LLLLLLLLLLLLLLRL.md) | 844 | 10,187,948,616 | 10,187,948,653 | (+2, +2) |

The number of moves alone can mislead. Three recorded candidates for period 396 with the same displacement magnitudes and absolute winding have shortest repeats of 46, 16 and 16 edges. The 508-move candidate has 46. None covers this 20-edge drawing. The [volunteer replays](data/single-right/witnesses.json) retain their ordered turns. [How we checked the cycles](METHODS.md#one-right-turn-in-the-rule) · [Scope of priority claims](SOURCES.md#one-right-turn-in-the-rule)

## The 80-edge drawing

[LRRRLRRL](rules/08/LRRRLRRL.md) and [its double](rules/16/LRRRLRRLLRRRLRRL.md) add one drawing and one illustrated traversal in v1.9.0. The 564 moves translate the ant by (−4, +4). Identifying edges related by (−2, +2) leaves 80 undirected edges. Both halves of the archived cycle cover all 80. Starting phase matters. Of the 564 cyclic windows of 282 moves, 526 cover all 80 edges, 34 cover 79 and four cover 78. None can have displacement (−2, +2) because 141 steps on each axis force both components to be odd.

**Two ways to walk the same edges.** Among the [1,515 numbered replays](data/period-564/volunteers.csv.gz), there are 49 orders on 29 drawings. Exactly 797 yield this drawing. Rule 1,206,673 is one of the 548 following the atlas traversal. Reflect the turns and start at phase 525 of its full-event trace to match all 564 turns. The other 249 follow the order of rule 2,494,062. Its closest alignment starts at phase 554 without reflection and differs at 74 turns. These are comparison records outside the illustrated catalogue.

| Route length | Distinct routes in each walk | Routes with unequal counts across the two walks |
|---|---:|---:|
| 1 step | 160 | 0 |
| 2 steps | 282 | 0 |
| 3 steps | 412 | 16 |

Here a route has a starting site modulo (−4, +4) and a sequence of compass steps. At phase 148 the two walks start at (587, 1,640) in the atlas frame. The atlas ant goes south, west, north. The other goes south, east, north. This latter three-step route is absent at that site and its translates throughout the atlas cycle. [Explore every phase](https://lcww1.github.io/turmite-highway-atlas/shapes/f2295eb2e11e87a1b22b.html#comparison)

**A limit of visit histograms.** At a fresh site the traversal requires the first eleven turns `LRRRLRRLLRR`. After reflection where needed, all four [cited walks](SOURCES.md#the-80-edge-drawing) have the same signed departure histogram, yet they split across two distinct 80-edge drawings. The second drawing accounts for 361 of the numbered replays. Equal counts alone cannot identify the drawing or the order.

## Period 922

[The LLLLRRLR drawing](https://lcww1.github.io/turmite-highway-atlas/shapes/4a56aecca7370c94036b.html#departures) repeats after a shift of (-1, +5). The repeating strip has **128 undirected unit edges**. Its order is already present in the [Field Atlas trace](https://github.com/lcww1/turmite-field-atlas/blob/418d722c3c4c8c0fc264b9e171241bf27ced81c0/data/short-sweep/periods.csv#L9194-L10115).

In a copy far enough ahead to reach fresh ground, the ant must spell the same sequence of turns at each translated cell. For example, (204, 965) in the illustrated frame has 31 departures across three successive periods. They spell `LLLLRRLRLLLLRRLRLLLLRRLRLLLLRRL`. To reconstruct the sequence, translate each period by its signed drift and concatenate departures in time order. Beyond the span of the period, no translated copy can reach the site. Every shorter visit sequence is a prefix of the longest.

For a proposed length, repeat the corresponding prefix and compare all 31 letters, allowing whole-word reflection. Only `LLLLRRLR` and `LLLLRRLRLLLLRRLR` survive through length 16 in the L-first convention. This necessity test is specific to the ordered traversal. The [blank replays](METHODS.md#period-922) prove that both do reach it.

## The short-rule collection

The [50 primitive rules](catalogue/short-proof-index.md) have 44 distinct orders on 26 drawings. Primitive refers to the spelling of the rule. Different primitive words can follow the same path. The gallery combines 45 original plates with [five later short proofs](data/sweep/). Six extra repeated spellings bring the total to 56 literal words through length eight. The 252- and 396-move examples on the follow-up sheet give two orders on the same 24-edge drawing.

## Period 996

[The LLLLRLRR drawing](https://lcww1.github.io/turmite-highway-atlas/shapes/9ac987b02f0ff845bce5.html#departures) repeats after a shift of (-4, +4). The repeating strip has **148 undirected unit edges**. Its order is already present in the [Field Atlas trace](https://github.com/lcww1/turmite-field-atlas/blob/418d722c3c4c8c0fc264b9e171241bf27ced81c0/data/short-sweep/periods.csv#L7442-L8437).

In a copy far enough ahead to reach fresh ground, the ant must spell the same sequence of turns at each translated cell. For example, (-465, 422) in the illustrated frame has 20 departures across three successive periods. They spell `LLLLRLRRLLLLRLRRLLLL`. To reconstruct the sequence, translate each period by its signed drift and concatenate departures in time order. Beyond the span of the period, no translated copy can reach the site. Every shorter visit sequence is a prefix of the longest.

For a proposed length, repeat the corresponding prefix and compare all 20 letters, allowing whole-word reflection. Only `LLLLRLRR` and `LLLLRLRRLLLLRLRR` survive through length 16 in the L-first convention. This necessity test is specific to the ordered traversal. The [blank replays](METHODS.md#period-996) prove that both do reach it.

## The 36-edge drawing

[Compare 484, 484 and 488 moves](https://lcww1.github.io/turmite-highway-atlas/shapes/64646b02f4ecc12a4a25.html#comparison). The nine-letter rule `LLLLRLRRL` and the [2023 volunteer example](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=210657071&fields=1023) agree on every directed edge count modulo the full period drift. Their longest shared stretch is 242 moves. The 488-move `LLLRRRLLL` uses the same 36 edges per unit diagonal repeat with a different distribution. The [source review](SOURCES.md#the-36-edge-drawing) credits the earlier drawing and distinguishes the three orders. The v1.19.0 index includes the two nine-letter traversals and the [1,772-move ten-letter walk](rules/10/LLLLLRLRRL.md). The longer volunteer example is a comparison outside its length range. [Compare six diagonal repeats](https://lcww1.github.io/turmite-highway-atlas/shapes/64646b02f4ecc12a4a25.html#equal-distance).

## A third match from length thirteen

The [32-edge drawing](https://lcww1.github.io/turmite-highway-atlas/shapes/6ca95678eb8ebcc43639.html#crossings) first entered the illustrated catalogue with three distinct periods in v1.22.0. The eleven-letter proof sheet matched the earlier 268-move example to a 620-move walk. The thirteen-letter batch then supplied a 288-move walk. [Evidence](SOURCES.md#the-32-edge-drawing) · [Crossing counts](METHODS.md#the-32-edge-drawing)

## All drawings in the thirteen-letter replay sheet

[Browse 72 additions](https://lcww1.github.io/turmite-highway-atlas/shapes.html?set=13#browse) or [limit the index to the 32 shared with the fourteen-letter batch](https://lcww1.github.io/turmite-highway-atlas/shapes.html?set=shared#browse). The other 26 of the 98 drawings were already illustrated. Each new page lists the thirteen-letter walks in order of increasing period and links to the other sheet where the same drawing occurs.

On [one strip of 36 edges](https://lcww1.github.io/turmite-highway-atlas/shapes/e508ef3d79ac5617da84.html#length13), eight thirteen-letter rules have eight different periods. They take 148, 152, 164, 216, 240, 244, 372 and 436 moves. [Sources](SOURCES.md#the-72-thirteen-letter-drawings) · [Verification](METHODS.md#the-72-thirteen-letter-drawings)

## All drawings in the fourteen-letter replay sheet

[Browse the 111 additions](https://lcww1.github.io/turmite-highway-atlas/shapes.html?set=14#browse) · [See the 44 with fifteen-letter matches](https://lcww1.github.io/turmite-highway-atlas/shapes.html?set=shared15#browse)

Six fourteen-letter rules share [a drawing with 76 unit edges per repeat](https://lcww1.github.io/turmite-highway-atlas/shapes/504c147b42e021eb2288.html#length14). Two walks take 264 moves each. Their turn strings remain different after cyclic alignment and reflection. [Earlier evidence](SOURCES.md#the-111-fourteen-letter-drawings) · [Verification](METHODS.md#the-111-fourteen-letter-drawings)

## Length fifteen and the long comparison

In v1.31.0 all 284 drawings from the fifteen-letter reports are represented. The [154 additions](data/expansion-15/members.csv) include 61 that recur in the next length’s proof sheet. Those matches remain separate from illustrated membership. A further sixteen-letter plate compares two diagonal walks with the same spatial shift and different edges. See the [comparison](https://lcww1.github.io/turmite-highway-atlas/shapes/28c5d3d4669e100d41ad.html#long-pair), [earlier sources](SOURCES.md#the-154-fifteen-letter-drawings) and [checks](METHODS.md#the-154-fifteen-letter-drawings).

## Sixteen-letter coverage

All [434 drawings from the sixteen-letter sheet](https://lcww1.github.io/turmite-highway-atlas/shapes.html?set=sheet16#browse) are represented. The [224 additions](data/expansion-16/members.csv) include 203 drawings with one rule, 18 with two, two with three and one with four. The count here concerns the 249 added rules. See [earlier comparisons](SOURCES.md#the-224-sixteen-letter-drawings) and [verification](METHODS.md#the-224-sixteen-letter-drawings).

## Closing the shorter gaps

The [ten shorter cards](data/expansion-short/members.csv) give eight additional drawings and two cross-length comparisons. In the nine-letter example LLRLRLRRL the longer walk takes four additional moves. In the eight-letter example LLRRRLRR the longer walk takes 1,232 additional moves. [Verification](METHODS.md#eight-shorter-drawings) · [Sources](SOURCES.md#eight-shorter-drawings)

## One drawing across the second single-right family

For every admissible split of the 29-right-turn construction at every length from five, a [33-case reduction proved in Lean](FAMILY24.md#lean-proofs) gives the 24-edge footprint of `LLLRL`. The [four orders at length five](https://lcww1.github.io/turmite-highway-atlas/family24.html#four) include the observed blank traversal. The prepared seeds are separate experiments and do not add blank-start records or change the index totals.

[The selection study](SELECTION.md) supplies separate blank-start certificates for longer words in all four period-332 orders. Its comparison table is independent of the original illustrated census.

[The multiplicity study](MULTIPLICITY.md) proves the per-site counts and adds five supplementary blank-start orders for periods 5,132, 11,372 and 22,572. These contribute no additional drawing.

The [prescribed-order explorer](https://lcww1.github.io/turmite-highway-atlas/realisation.html) gives blank proofs for the five larger traversals, adds period-412 examples and lets readers generate further primitive rules. All are supplementary to the main index.

[All 15 period-412 orders](https://lcww1.github.io/turmite-highway-atlas/period412.html) now have blank-start witnesses, including 15 at the same rule length. All belong to the existing 24-edge drawing. The supplementary rules leave the main catalogue totals unchanged.

[All 36 period-492 orders](https://lcww1.github.io/turmite-highway-atlas/period492.html) now have blank-start witnesses. All 122 certificates in this supplementary study belong to the existing 24-edge drawing. The main catalogue totals are unchanged.

[All 70 period-572 orders](https://lcww1.github.io/turmite-highway-atlas/period572.html) now have blank-start witnesses. The 184 supplementary rules at periods 412 and 572 all follow the existing 24-edge drawing. The main catalogue totals are unchanged.

[All 120 period-652 orders](https://lcww1.github.io/turmite-highway-atlas/period652.html) and [the three new 72-letter examples](https://lcww1.github.io/turmite-highway-atlas/period572.html#pick-59) lie on the same 24-edge drawing. The atlas now has a primitive blank witness for every one of the 245 admissible cyclic orders in this family from reference five through nine. [Proofs and counts](PERIOD652.md)
