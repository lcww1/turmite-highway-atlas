Searching for delayed captures of the LLRLL square
=================================================

The atlas contains 65,535 left-first L/R words of lengths one through sixteen. Each literal starts at the origin facing north on its own blank board. Time counts completed moves. An exact delayed capture means that after two possibly different finite times, the physical head position agrees at every later move. The positive match theorems also prove equality of incoming headings.

The exact reference circuit
---------------------------

On the LLRLL circuit every read from move 2,108 onward consults at most six prior departures, and the value six recurs arbitrarily late. The affine circuit eventually leaves any prescribed finite set of cells. Choose a late cell attaining six outside the cells of both initial transients. Its first seven exits force the candidate's cyclic turns at indices zero through six to agree with LLRLLLL. This argument allows arbitrary delays on both blank orbits. It rules out 64,510 atlas literals forever for this exact absolute path.

Lean verifies the necessary condition and the duplicate-free list of 1,025 eligible spellings. It separately proves that exactly three length-at-most-sixteen words reproduce the entire reference head path from move zero. They are LLRLL, LLRLLLLRLL and LLRLLLLRLLLLRLL. All three spell the same periodic turn sequence. Their equalities concern positions and headings. The stored colours use each literal's own modulus.

Search and signal strength
--------------------------

The reference has eight growing 24-move segments per pair of laps. Their turn words are cyclic rotations of LLLLLLLLLLRRLLRLLLLLLLLR. Using zero-based offsets into that spelling, the eight phases in clockwise order are 8,12,16,9,12,8,13,16. templates.json gives the physical ordering and all fixed turn strings.

The initial screen compared two consecutive north-record laps up to a space and time shift. It replayed all 1,025 eligible words through five million moves. The deeper search restarted all 1,025 from blank and examined 100,000,000 moves per literal. Its clock test starts at a corner turn word regardless of position, heading or preceding frontier record. Each admissibly spaced pair is tested against every turn of a reference double lap and the opening 72 turns of the next one. All 1,025 reached the requested depth.

A chosen 64-turn marker starts eight moves into each double lap. The first three stages are checked directly. From stage three, a growing block has at least 72 moves. A 64-turn window entering that block from a fixed piece sees the same initial turns at every larger stage. A window starting in its final 63 moves sees the same following fixed piece or pieces. A wholly internal window is a phase of the repeated tile, and none of its phases gives this marker. Thus adding another tile produces no new occurrence and preserves the existing corner occurrence, including at the join between stages. Exact marker placement in the short stages is recorded in anchor-check.json. The screen looks for fully observable intervals. A merger near or beyond the horizon can escape detection.

Of the 1,025 eligible rules, 630 made a run of at least 1,000 consecutive copies of the canonical tile in each of the four directions. 384 displayed all six chosen local corner signatures somewhere. 233 yielded at least one admissible marker spacing. There were 64,117 such spacings. The exact full-turn comparison accepted 1,016 double laps for each of the three spellings of the reference and zero for every other word. A separate rolling-hash run gave the same per-rule counts. The direct turn comparison is the reported result.

The five-rule alternative
-------------------------

Comparison at the same north heights exposed a second circuit. Four sampled double laps beginning at north levels 14, 16, 18 and 20 supplied the initial candidates. frontier-comparison.csv covers the 47 words whose prescribed N,E,S,W levels were observed in order on all four sampled lap pairs within 55,000 moves. A separate two-lap search against the alternative reference found the following five spellings. The formal proofs use independent blank seeds and a common set of affine side segments.

Literal                 First north hit at (-2,6)
LLRLLLLRRLLRL                   888
LLRLLLLRRLLRLLLR                888
LLRLLLLRRLRRLLRR                896
LLRLLLLRRLRRLRLR                928
LLRLLLLRRRRLLRLR              1,036

They agree in absolute position and incoming heading at every subsequent move after these checkpoints. The two words entering at 888 already have identical head paths from blank. Different first-hit times prove that the remaining three have different blank transients, giving four distinct histories. All five have four unbounded frontiers and cannot form a highway with nonzero displacement.

All eight growing segments in both circuits are rotations of the same 24-turn word. From the reference's north heights 8 and 9 onward, the south and west legs agree move for move in position and heading at every scale. For pair index n the common intervals contain 186+48*n and 238+48*n moves respectively. At the absolute first hit of x=12+2*n, however, the reference has y=7+2*n and the alternative has y=5+2*n. This discrepancy occurs at arbitrarily large levels. The first hits exceed any proposed finite starting times, so eventual equality in absolute coordinates would force both heights to agree. Lean proves this exclusion for every one of the five and every pair of proposed starting times.

The other 1,017 eligible spellings have no observed delayed full match through the search horizon. The present theorems leave their eventual capture of the reference open.

Evidence and reproduction
-------------------------

The key theorem files are TurmiteLean/Highways/LLRLL/Captures.lean, TurmiteLean/Highways/LLRLL/Variant.lean and TurmiteLean/Highways/LLRLL/Variant/CommonSides.lean. The incremental bundle contains local commit 219526b54cb2edcadd594d77fd6b37a54d6bb1a6 and requires parent 0dfd96a6d4969d3953741a7afad8f66c137ba659. The whole project builds with Lean 4.34.1. To build the audited entry point in a checkout of this commit, run

  lake build +TurmiteLean.Highways.LLRLL.Variant.CommonSides:olean

The search-source archive includes the C++ exact matcher, its immutable templates, the full eligible input, the initial north-lap search source and reproduction commands. scan-100000000.csv has one row per eligible literal. search-summary.json records the source atlas SHA-256.

Production TurmiteCore agreed with an independent sparse walker on all head components and the entire nonzero tape at 24 endpoints over the eight literals. These include the first east hits at x=12 and x=60. Native Golly 5.0 agreed at the three endpoints of the five-letter reference. The seven other literals exceed the validated Golly bridge's eight-letter limit. These endpoint checks measure the current colour field. The infinite path conclusions come from Lean.

The independent nanoda audit checked 5,776 declarations covering all 16 named results. The only axioms in the closure are propext, Classical.choice and Quot.sound. It rejects unpermitted axioms. From this directory the audit can be replayed with

  gzip -dc nanoda/closure.ndjson.gz | nanoda_bin nanoda/config.json
