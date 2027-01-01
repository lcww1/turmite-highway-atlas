# Turmite Highway Atlas

How many ways can an ant trace the same drawing? In [one family](FAMILY24.md) the drawing has 24 edges per spatial repeat, and [1,456 different turn orders](PERIOD1292.md) have least period 1,292. Choose any of those orders and any length of at least 461 letters. A primitive rule of that length reaches it from a blank grid. The smallest common length is open.

**[Browse the atlas](https://lcww1.github.io/turmite-highway-atlas/) · [Rule records by length](catalogue/README.md) · [Open problems](OPEN_PROBLEMS.md) · [Check a rule](#check-a-rule) · [Download the ledger](data/coverage/rules.csv) · [Explore the drawings](https://lcww1.github.io/turmite-highway-atlas/shapes.html) · [Browse studies](https://lcww1.github.io/turmite-highway-atlas/studies.html)**

**1 January 2027** · [406 highways from 100 billion moves](https://lcww1.github.io/turmite-highway-atlas/index.html?view=hundred-billion#catalogue) · [118 added drawings](https://lcww1.github.io/turmite-highway-atlas/shapes.html?set=hundred-billion#browse) · [Three clocks and Lean certificates](https://lcww1.github.io/turmite-highway-atlas/frontier.html#clocks) · [Results, cost and next experiments](FRONTIER.md#what-the-extra-moves-bought)

**29 December 2026** · [21 more twelve-letter highways by ten billion moves](data/radeon-ten/README.md) · [Browse the plates](https://lcww1.github.io/turmite-highway-atlas/index.html?view=radeon-ten#catalogue) · Five added drawings and 14 added turn orders.

**29 December 2026** · [Twenty twelve-letter highways in 1,426 rules](data/radeon-twelve/README.md) · [Browse the plates](https://lcww1.github.io/turmite-highway-atlas/index.html?view=radeon-twelve#catalogue) · Three added drawings and 15 added turn orders.

**28 December 2026** · [Seven previously reported twelve-letter highways](data/late-twelve/README.md) start after the earlier 100-million-move cutoff. Periods 482 and 500 add two drawings to the illustrated index.

**21 December 2026** · [384 more highways from the ten-billion-move search](FRONTIER.md) · [Browse the new plates](https://lcww1.github.io/turmite-highway-atlas/index.html?view=ten-billion#catalogue) · [124 added drawings](https://lcww1.github.io/turmite-highway-atlas/shapes.html?set=ten-billion#browse)

## Check a rule

From this checkout, use Python 3 with its standard library.

```sh
python3 tools/verify_two.py .
```

[LLR](rules/03/LLR.md) and [LLRLLR](rules/06/LLRLLR.md) follow the same path. Their positions translate by (−1, −1) every 18 moves from move 38. Incoming headings agree from move 39. The colours read repeat from **39** and **55** respectively. The checker replays both literal starts, tests the forward rays and compares the resulting traces to their SHA-256 digests and the published CSVs. Move 54 on the longer word passes the pose test and fails the ray test.

[How propagation works](METHODS.md) · [Check the Lean proof](VERIFICATION.md#formal-proofs) · [Try a failed entry](data/fixtures/p14784-near-miss/) · [All reproduction commands](CHANGELOG.md#reproduce-a-record)

## Which rules are settled?

<!-- coverage-summary -->
As of 2027-01-01, the ledger answers the highway question for **13,885 of 65,535** L-first words of lengths 1–16. Every literal starts at the origin facing north on a blank lattice.

| Outcome | Words | What the evidence establishes |
|---|---:|---|
| Highway | 9,770 | The head path eventually repeats with a fixed nonzero displacement. |
| Highway excluded | 4,115 | A translating path is impossible. Other questions about growth can remain open. |
| Finite evidence only | 51,650 | The reviewed searches leave the long-term outcome open. |
| Report awaiting proof | 0 | A report alone cannot establish propagation. |

The highway total includes 5,286 illustrated rules, 309 external certificates, 4,148 archived replays and 27 paths inherited by literal repetition. Each spelling counts once. The illustrated rules trace **1,029 drawings in 1,933 turn orders**. Within this catalogue 86 proved openings cover 3,158 spellings.

## Prior reports

Historical priority is unassessed for [1,244 sixteen-letter frontier additions](FRONTIER.md) and two twelve-letter searches with [20](data/radeon-twelve/README.md) and [21](data/radeon-ten/README.md) results. The earlier review below covers the other illustrated rules.

**3,961** rules have an earlier rule-level report and 2 have a published family description. **8** repetitions inherit prior reports and 1 had an earlier escape flag. Of the [29 blank starts with no earlier determination in the sources reviewed](catalogue/apparently-novel.md), 29 have an earlier drawing and 12 have no earlier matching traversal in those sources. [Review scope](SOURCES.md) · [Drawing comparisons](SHAPES.md)
<!-- /coverage-summary -->

[Look up a word](https://lcww1.github.io/turmite-highway-atlas/coverage.html) · [Counts by length](data/coverage/by-length.csv) · [Summary JSON](data/coverage/summary.json) · [Search limits](https://lcww1.github.io/turmite-highway-atlas/coverage-notes.html)

## Open problems

[Explore unresolved rules](https://lcww1.github.io/turmite-highway-atlas/open-problems.html) · [Problem statements](OPEN_PROBLEMS.md) · [Download the short-rule register](data/open-problems/short-rules.csv)

The 18 December 2026 cohort began with 157 unresolved literal starts through eight letters. [Nine exclusions](https://lcww1.github.io/turmite-highway-atlas/coverage-notes.html#short-exclusions) leave **148 open spellings and 144 primitive roots**. Each spelling has a permanent ID and a link to its current coverage record. The [31 December review](OPEN_PROBLEMS.md) covers all eight questions. The [single-right problem](https://lcww1.github.io/turmite-highway-atlas/open-problems.html#OP-02) has 18 lengths left below 65. The new [lap theorem](https://lcww1.github.io/turmite-highway-atlas/open-problems.html#OP-05) transfers the polynomial discovery question from LLRR to every fixed dilation.

[LRLL with one painted cell](https://github.com/lcww1/turmite-lean/tree/811ac1e2411f2076f6a18e8839c71d21b811fad8/studies/prepared-lrll) has no highway. Its path first differs from blank after move 18, leaving blank LRLL open. The [five-letter studies](data/open-problems/phase-runs.csv) now include 24 trillion moves for LLRRL and 48 trillion for LRRLL. Both remain open.

[Induction for LRL](https://github.com/lcww1/turmite-field-atlas/tree/8b3bad8f5ebdf4bbe2e66519284086d2a0e702f8/data/short-sweep/induction/seven) forces a nonzero return of radius at least seven in every 3,636,021 moves. If seven were an eventual upper bound, the path would need at least 82 moves per column of net drift. At least 16 active sites are required at each distant last entrance. [At most six useful writes per column can last five or more crossings](https://github.com/lcww1/turmite-field-atlas/tree/8b3bad8f5ebdf4bbe2e66519284086d2a0e702f8/data/short-sweep/induction/seven/renewal/upper). Every adjacent pair of gaps must use a write lasting one or two crossings. If the stock stays at 16, [at least 59 replacements per 13 columns must last only one or two crossings](https://github.com/lcww1/turmite-field-atlas/tree/8b3bad8f5ebdf4bbe2e66519284086d2a0e702f8/data/short-sweep/induction/seven/renewal/upper/short) on average. [Check a candidate period](https://lcww1.github.io/turmite-highway-atlas/open-problems.html?bound=LRL#short-bounds) or see the [Lean supply argument](https://github.com/lcww1/turmite-lean/tree/c04afa13fc5f8e907878cbaa4b2f49c402aeba80/studies/radius-induction).

[LRRRRRRLLLLLRRLR expands on four sides](https://github.com/lcww1/turmite-lean/tree/5d1dc1056e7c6d98a103063cb20bda9dca50b14c/studies/four-edges). The Lean kernel proves perpetual expansion assuming a finite test. Compiled Lean checked that test from blank through move 99,999,040,109. The original ten-billion endpoint remains in the frontier table.

[The arbitrary-length theorem](https://github.com/lcww1/turmite-lean/tree/a6182cffaedc56688d76156540d62d51bbbc6fb7/studies/delayed) extends all 167 cases below to every valid finite seed. Concatenate one or more runs of at least three Ls, each followed by RR, then append any number of Ls. The result and its L/R reflection have logarithmic maximum displacement, a recurring site and arbitrarily long and wide first returns from any valid finite paint and pose. Phase zero matters. The shifted word LLRRL remains open. The additional evidence leaves the blank classifications unchanged.

[Logarithmic growth and first returns](https://github.com/lcww1/turmite-lean/tree/a2ec3f22dec2ddf660233f50b3d5594142f13136/studies/logarithmic) covers [167 exact spellings](data/coverage/logarithmic.csv) from blank. The new short decisions are **LLLLLRR**, **LLLLRRL** and **LLLRRLL** in OP-01. These leave the four named five-letter phases in OP-08 open. The Atlas retains the [earlier reflection proof for LLLRR](https://github.com/lcww1/turmite-lean/tree/9b4d631c229ab18913abc1131300162fc13b6da5/studies/lllrr) alongside the general finite-seed theorem.

[First returns and memory](https://lcww1.github.io/turmite-highway-atlas/open-problems.html#OP-08) covers unbounded ages for four expanding walks and [four logarithmic walks](https://github.com/lcww1/turmite-lean/tree/a6182cffaedc56688d76156540d62d51bbbc6fb7/studies/delayed) in the original register. Josh Miller’s [RRRLL proof](https://github.com/josh150/rrrll-finite-starts/tree/281f753996d91165139c4d9750fe4defdf0fe660) gives logarithmic growth after reflection. The [Lean bridge](https://github.com/lcww1/turmite-lean/tree/9b4d631c229ab18913abc1131300162fc13b6da5/studies/lllrr) settles both questions for LLLRR. Eight open roots have fixed lower bounds at arbitrarily late times. [Explore a trip](https://lcww1.github.io/turmite-field-atlas/studies/short-sweep/returns/) or [check the proofs](https://github.com/lcww1/turmite-lean/tree/ab58e739d766bbda5ca7f40041e936fc698af038/studies/return-excursions).

The [return and onset calculator](https://lcww1.github.io/turmite-highway-atlas/open-problems.html#short-bounds) covers the four shortest open roots, their doubles and four open five-letter phases. It also shows why every period fails for LLLRR. The [scan records](data/sweep/short-powers.csv) give the clocks and matching lengths.

[One suffix, six highways](PERIOD1132.md) takes all three shortest constructions through reference seventeen, keeping all 205 or 206 choices. [Compare the continuations](https://lcww1.github.io/turmite-highway-atlas/period1132.html#shared) and see why some choices force periods 788, 844 or 900 instead.

[One suffix, seven highways](PERIOD1212.md) extends all seven shortest unwrapped constructions through reference eighteen. [Download the seven rules](https://lcww1.github.io/turmite-highway-atlas/period1212.html#shared) or [see when two excursions can trade places](https://lcww1.github.io/turmite-highway-atlas/period1212.html#exchange).

[One suffix, eight highways](PERIOD1292.md) extends all twelve constructions through reference nineteen. [Choose an extension](https://lcww1.github.io/turmite-highway-atlas/period1292.html#shared) or [explore all 128 endings](https://lcww1.github.io/turmite-highway-atlas/period1292.html#exchange) of a family in which seven free letters preserve the same traversal.

## What does each proof cover?

The [claims](data/claims.csv) and [evidence](data/evidence.csv) distinguish blank entry, indefinite propagation, least period, earliest onset and exclusion. A numerical approach to a certified entrance can coexist with a formal proof of the future. [Verification guide](VERIFICATION.md) · [Square and strip sources](data/coverage/proofs/)

## Research beyond the ledger

- [Which waits remove the last witness?](https://lcww1.github.io/turmite-highway-atlas/covers.html) Try a single test and an irredundant pair on the same start. [Short note and conditional proof](https://github.com/lcww1/turmite-lean-interop/blob/0b89618baef0f549eae9f5a1b48bb716b05d509e/studies/atlas-cohort/RESULTS-COVERS.md) · [437 paths from blank](https://lcww1.github.io/turmite-highway-atlas/paths437.html)
- [When the last shared witness disappears](https://lcww1.github.io/turmite-highway-atlas/loss260.html) Try [two necessary waits](https://lcww1.github.io/turmite-highway-atlas/loss260.html#two), [18 residue plans](https://lcww1.github.io/turmite-highway-atlas/minima.html) and [427 blank walks](https://lcww1.github.io/turmite-highway-atlas/paths427.html). [Short note and Lean proofs](https://github.com/lcww1/turmite-lean-interop/blob/3577be4ff97036019cd58878ec894da5aa4f07bd/studies/atlas-cohort/RESULTS-LOSS.md)
- [What can two snapshots prove?](https://lcww1.github.io/turmite-highway-atlas/residues.html) Try a proposed spatial shift, compare [418 walks proved from blank](https://lcww1.github.io/turmite-highway-atlas/paths418.html) and [explore initial waits](https://lcww1.github.io/turmite-highway-atlas/waits.html). [Research note and proofs](https://github.com/lcww1/turmite-lean-interop/blob/b3234c84d1c23c5edcfd88c19e9ea122125822f9/studies/atlas-cohort/RESULTS-WAITS.md)
- [How many highway tests can one cell defeat?](https://lcww1.github.io/turmite-highway-atlas/peak10.html) Compare [five simultaneous interruptions](https://lcww1.github.io/turmite-highway-atlas/peak5.html) with ten and inspect [403 walks from blank](https://lcww1.github.io/turmite-highway-atlas/paths403.html). [Research note](https://github.com/lcww1/turmite-lean-interop/blob/6567685c756fe1adfd6dc2de1fb72299abc18d54/studies/atlas-cohort/RESULTS-FIVE-TEN.md)
- [When the corner switches](https://lcww1.github.io/turmite-highway-atlas/switch56.html) The period-124 highway from blank has 406 interrupted pairs of start and lag, including 84 starts with two simultaneous interruptions. [368 primitive paths](https://lcww1.github.io/turmite-highway-atlas/paths368.html) · [Lean proof and short note](https://github.com/lcww1/turmite-lean-interop/blob/38860eaff39e8edf5991ffdcbae504a81da94628/studies/atlas-cohort/RESULTS-SWITCH56.md)
- [Ten changes between losses](https://lcww1.github.io/turmite-highway-atlas/switch48.html) Two new corners last one move and 669,636 moves. [348 primitive paths](https://lcww1.github.io/turmite-highway-atlas/paths348.html) · [Lean proof and short note](https://github.com/lcww1/turmite-lean-interop/blob/6d97ee1a2ff46b8a24d24a8afa71a147406fdd1e/studies/atlas-cohort/RESULTS-SWITCH48.md)
- [One loss or two?](https://lcww1.github.io/turmite-highway-atlas/ray-losses.html) Compare identical 9 × 9 windows and a blocker 55 cells away. [331 paths](https://lcww1.github.io/turmite-highway-atlas/paths331.html) · [Short note and Lean proofs](https://github.com/lcww1/turmite-lean-interop/blob/8ea4150cbf9dc968a7274ee5b9a1c18be2137283/studies/atlas-cohort/RESULTS-SWITCH40.md).
- [One landing, two losses](https://lcww1.github.io/turmite-highway-atlas/joint-losses.html) Follow the last two of 32 extreme sites around a unit square. [311 primitive paths](https://lcww1.github.io/turmite-highway-atlas/paths311.html) · [Research note](https://github.com/lcww1/turmite-lean-interop/blob/e4ecd745061a27d77a3e2109c73243dba142e5d0/studies/atlas-cohort/RESULTS-SWITCH32.md).
- [Fifty cells away](https://lcww1.github.io/turmite-highway-atlas/corner-losses.html) Follow 27 extreme sites and see how one step can replace two sites. [289 primitive paths](https://lcww1.github.io/turmite-highway-atlas/paths289.html) · [Research note](https://github.com/lcww1/turmite-lean-interop/blob/2feb4176956f057fbb480cb00586023c5d1faefd/studies/atlas-cohort/RESULTS-SWITCH24.md).
- [Twice around a square](https://lcww1.github.io/turmite-highway-atlas/extreme-visits.html) Follow 22 extreme sites and their exact loss times, then compare a later conditional passage. [264 primitive paths](https://lcww1.github.io/turmite-highway-atlas/paths264.html) · [Research note](https://github.com/lcww1/turmite-lean-interop/blob/7f10454cf472902373eca4368fd842b17dacab5b/studies/atlas-cohort/RESULTS-SWITCH16.md).
- [What a snapshot remembers](https://lcww1.github.io/turmite-highway-atlas/corner-history.html) Inspect the 102,375,435-move control from blank and a separate conditional corner switch. [Two interruptions](https://lcww1.github.io/turmite-highway-atlas/drift-lines.html) · [237 paths](https://lcww1.github.io/turmite-highway-atlas/paths237.html) · [Research note](https://github.com/lcww1/turmite-lean-interop/blob/1321e526e06674cd2728a975cf56f44e0aee400a/studies/atlas-cohort/RESULTS-102375435.md).
- [Opposite corners](https://lcww1.github.io/turmite-highway-atlas/opposite.html) Compare two blank starts and a conditional switch on one rule. [Follow repeated sites](https://lcww1.github.io/turmite-highway-atlas/site-runs.html), [explore 218 paths](https://lcww1.github.io/turmite-highway-atlas/paths218.html) or [read the Lean result](https://github.com/lcww1/turmite-lean-interop/blob/ebac1d8b9e88fd0751dbf7eb13a16dab86508aae/studies/atlas-cohort/RESULTS-92274688.md).
- [Three interruptions, one recovery phase](https://lcww1.github.io/turmite-highway-atlas/gap726.html) Follow three columns of old marks on `LLRRRLRLRRLLLR`, [read the Lean result](https://github.com/lcww1/turmite-lean-interop/blob/880f3d1af0817f294602957b3ba1250f270c47c2/studies/atlas-cohort/RESULTS-83886080.md) and [compare 200 verified paths](https://lcww1.github.io/turmite-highway-atlas/paths200.html).
- [Two interruptions, one last mark](https://lcww1.github.io/turmite-highway-atlas/marked196.html) See why two gaps on `LLLLLRLLLRLRLLR` end at 86,874 and [compare 184 paths](https://lcww1.github.io/turmite-highway-atlas/paths184.html). [Short note and proofs](https://github.com/lcww1/turmite-lean-interop/blob/231d317156b30648443ada2641c9296345aea935/studies/atlas-cohort/RESULTS-75497472.md).
- [Nine interruptions from blank](https://lcww1.github.io/turmite-highway-atlas/return60.html) Follow the marked corners on `LLLLLLRRLRRR` and [compare 154 paths](https://lcww1.github.io/turmite-highway-atlas/paths154.html). [Research note and Lean proofs](https://github.com/lcww1/turmite-lean-interop/blob/4da8c061559326ebcb7601872829105dd299fc0c/studies/atlas-cohort/RESULTS-67108864.md).
- [Can a highway rectangle fail again?](https://lcww1.github.io/turmite-highway-atlas/returns.html) Check all period multiples for blank `LLRL`. [Compare 128 paths](https://lcww1.github.io/turmite-highway-atlas/paths128.html) with links to the proofs and a [short note](https://github.com/lcww1/turmite-lean-interop/blob/9448eafb57d38931935fcdfda8c808ab33971f3e/studies/atlas-cohort/RESULTS-58720256.md).
- [When do two edges move together?](https://lcww1.github.io/turmite-highway-atlas/hundred.html) Slide a period window along 100 primitive paths from blank. [Lean](https://github.com/lcww1/turmite-lean-interop/blob/44d64ccf0a847e0613cd535b6b2b88af718dc2ea/studies/atlas-cohort/RESULTS-50331648.md) accounts for 41 changes at the period boundary and nine paired changes.
- [When does the rectangle work?](https://lcww1.github.io/turmite-highway-atlas/short62.html) In 31 of 62 primitive rules, positions, poses, full observations and a successful rectangle begin at four distinct times. [TurmiteLean’s proofs from blank](https://github.com/lcww1/turmite-lean-interop/blob/75684c05b1b7bfb4475367bf535b5b88574156b7/studies/atlas-cohort/SHORT62.md) explain why a rectangular certificate can take up to 553 extra moves in this sample.
- [Which orders are reachable?](REALISATION.md) Departure counts constrain the possible opening letters. [Trace the construction through period 1,292](PERIOD1292.md) or [try one suffix at eight references](https://lcww1.github.io/turmite-highway-atlas/period1292.html#shared).
- [What changed at column 135,608?](https://lcww1.github.io/turmite-highway-atlas/sweep-mechanisms.html) Trace the first different turn, compare the [memory windows](https://lcww1.github.io/turmite-highway-atlas/sweep-mechanisms.html#memory), check the [LLRR growth test](https://lcww1.github.io/turmite-highway-atlas/sweep-mechanisms.html#discovery) and examine [56 prepared entrances](https://lcww1.github.io/turmite-highway-atlas/sweep-mechanisms.html#entrance). [Research data](https://github.com/lcww1/turmite-field-atlas/tree/06a4f642a058911fde0a5d2a0a92a03bbcd33b63/data/short-sweep/mechanisms) · [Formal results](https://github.com/lcww1/turmite-lean/tree/4b8b8e7e96eda1ac42ea5b54a083e0713ddb1173/studies/short-sweep/mechanisms) · [All sweep studies](https://lcww1.github.io/turmite-highway-atlas/sweep.html#mechanisms).
- [How much memory does a highway need?](https://github.com/lcww1/turmite-lean/tree/b540e60e23b4f4d7cb036508c5cb5b643829d8e8/studies/short-sweep/decisions/memory) A finite lookback criterion for mixed words connects local colour reads to an infinite translating tail.
- [What can finite experiments predict?](https://lcww1.github.io/turmite-field-atlas/studies/short-sweep/) Compare late escapes, expanding walks and failed forecasts. Longer words, prepared initial fields and changes made mid-walk are separate studies.

## Find the supporting work

This repository owns the blank-start ledger, illustrated records and comparison data. [TurmiteLean](https://github.com/lcww1/turmite-lean) indexes formal results by source revision. The [Field Atlas](https://github.com/lcww1/turmite-field-atlas) publishes the experimental records and replays. [Shared fixtures](https://github.com/timClicks/turmite-autoresearch/pull/49) connect the atlas with Tim McNamara’s project.

[Study history](CHANGELOG.md) · [Offline releases and checksums](https://github.com/lcww1/turmite-highway-atlas/releases) · [Source attribution](SOURCES.md)

## Maintaining the site

The [drawing index](shapes.html) links to each drawing in the published HTML. The [catalogue](catalogue/README.md) links to the individual Markdown records by word length.

After adding or removing public pages, run `python3 tools/build_sitemap.py` to refresh the [XML sitemap](https://lcww1.github.io/turmite-highway-atlas/sitemap.xml). It follows HTML links from the home page and omits query strings and fragments. Use `--check` to verify generated files without writing them.

## Licence and reuse

[How to cite the atlas](CITATION.cff)

Liam Welsh’s original code and Lean proofs use the [MIT licence](LICENSE). His original research text, figures and datasets use [CC BY 4.0](LICENSES/CC-BY-4.0.txt). [Scope, attribution and third-party material](REUSE.md)
