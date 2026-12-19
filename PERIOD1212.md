# Seven highways from one suffix and all 1,170 orders of period 1,212

[Choose a traversal](https://lcww1.github.io/turmite-highway-atlas/period1212.html) · [Download rules for seven periods](https://lcww1.github.io/turmite-highway-atlas/period1212.html#shared) · [Study data](data/family-24/period-1212)

**A needs 30 new letters at reference seventeen. At eighteen, C needs just 20.** All seven shortest unwrapped constructions from [the previous study](PERIOD1132.md) extend to eighteen. Their earlier blank trajectories still reach the prescribed highways. The new period is **1,372**. A second continuation of C gives a particularly short cyclic spelling.

Reference length $n$ describes the template. The actual word starts with six copies of $L^{n-2}RL$ with the last three letters removed. This prefix has $6n-3$ letters. Append a shared suffix, then optionally $k$ right turns. Each seven-reference theorem proves a primitive blank-start highway for every $k \ge 0$ at every $n$ from 12 to 18, with least periods **892, 972, 1,052, 1,132, 1,212, 1,292 and 1,372** respectively.

[The next study takes all twelve constructions through nineteen and tests all 128 endings of a new example at order 1,030.](PERIOD1292.md)

## The minimum for A

Keep all 205 choices following the reference prefix of [Case180x1](data/family-24/period-1052/Case180x1.lean). The old construction added 35 letters. With **30** more, we now have a suffix of **235** and a reference-seventeen rule of **334** letters. All three 30-letter successes also extend to reference eighteen. The [records](data/family-24/period-1212/minimum.csv) give each full word, orientation and split. The final column links to the proof for all six references through seventeen.

| Plate | Added letters | Order | Path | Pose | Full | Proof starts |
|---|---|---:|---:|---:|---:|---:|
| [Min1](data/family-24/period-1212/NextMin1/plate.png) | `RLLLRRRRLRLRRLLLRLRRLLRLLLLLRR` | 14 | 444,942 | 444,943 | 444,943 | [445,811](data/family-24/period-1212/SixMin1.lean) |
| [Min2](data/family-24/period-1212/NextMin2/plate.png) | `RRRRLLLLLLLLLLRLLRRRRLLLRRLRLL` | 958 | 283,166 | 283,167 | 283,179 | [283,553](data/family-24/period-1212/SixMin2.lean) |
| [Min3](data/family-24/period-1212/NextMin3/plate.png) | `RRRRRLRLRRRLRRRLRRLLLLLRLLRRLR` | 209 | 342,502 | 342,503 | 343,143 | [343,721](data/family-24/period-1212/SixMin3.lean) |

All clocks count physical moves from blank for the displayed, unpadded words. Path compares positions up to translation. Pose includes the heading, and full also includes the colour read before departure. Independent blank replays measure the first such times. Lean certifies propagation and least period from an aligned entrance, which can be later.

### What the minimum means

The [tree search](data/family-24/period-1212/tree.cpp) reads the actual number of previous departures without reducing it modulo a word length. At the first call for an unspecified turn, it explores both choices. A successful branch matches a prescribed unwrapped entrance including the full forward region. A prefix of length $j$ at depth $d$ accounts for $2^{d-j}$ strings. When the clock runs out, the [second pass](data/family-24/period-1212/resolve.cpp) checks each translated ray of a competing highway or continues the tree. The table counts complete strings in its middle three columns. Each row covers the whole tree at that depth, so different rows overlap.

| Tree | Depth | Period 1,292 | Period 900 | Needs another letter | Period-900 prefixes |
|---|---:|---:|---:|---:|---:|
| [tAd27](data/family-24/period-1212/tAd27.csv) | 27 | [0](data/family-24/period-1212/tAd27success.csv) | 1,064 | 134,216,664 | [383](data/family-24/period-1212/tAd27out.csv) |
| [tAd28](data/family-24/period-1212/tAd28.csv) | 28 | [0](data/family-24/period-1212/tAd28success.csv) | 2,739 | 268,432,717 | [994](data/family-24/period-1212/tAd28out.csv) |
| [tAd29](data/family-24/period-1212/tAd29.csv) | 29 | [0](data/family-24/period-1212/tAd29success.csv) | 6,964 | 536,863,948 | [2,480](data/family-24/period-1212/tAd29out.csv) |
| [tAd30](data/family-24/period-1212/tAd30.csv) | 30 | [3](data/family-24/period-1212/tAd30success.csv) | 17,181 | 1,073,724,640 | [5,733](data/family-24/period-1212/tAd30out.csv) |

The lower bound is a finite computation for this fixed 205-letter beginning and entrance criterion. The earlier depth-26 result is [here](PERIOD1132.md#how-many-letters-are-necessary). Every deeper tree reproduces the earlier deadline and competing prefixes before making new choices. The [ordered 21-turn blocks](data/family-24/period-1212/competingA.csv) independently identify the period-900 alternatives at depth 30. All 5,733 prefixes match the protected counts, 130 only at the second aligned start. See the [separation theorem](data/family-24/period-1132/Separation.lean) for the incompatibility of the resulting speeds.

**A repeated window can fail on the next move.** One [depth-29 prefix](data/family-24/period-1212/transients.csv) seemed to give period 108 with displacement $(-2,0)$ from move 599,567 through 600,000. At move 600,001 the cell $(-67,-40)$ had 15 earlier departures where translation predicted two. Another prefix first broke at 600,004. The [replay](data/family-24/period-1212/near.py) records each first contradiction and the next request for an extra letter. The search resumed these branches.

## Seven references

Read each [complete reference-eighteen word](data/family-24/period-1212/seventh.csv) after the first 105 letters to obtain the suffix. Each plate links to the drawing for the unpadded word. The last column links to the proof for all seven references. The A row keeps its previous 240 letters for comparison. Labels beginning with Min follow the shorter A construction.

| Plate | Kept | Added | Suffix | Order | Path | Pose | Full | Proof starts |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| [C](data/family-24/period-1212/NextC/plate.png) | 232 | 20 | 252 | 953 | 324,477 | 324,478 | 325,047 | [325,507](data/family-24/period-1212/SevenC.lean) |
| [B1](data/family-24/period-1212/NextB1/plate.png) | 232 | 61 | 293 | 34 | 430,385 | 430,386 | 430,982 | [431,322](data/family-24/period-1212/SevenB1.lean) |
| [C1](data/family-24/period-1212/NextC1/plate.png) | 232 | 43 | 275 | 953 | 383,974 | 383,975 | 384,544 | [385,004](data/family-24/period-1212/SevenC1.lean) |
| [C2](data/family-24/period-1212/NextC2/plate.png) | 232 | 43 | 275 | 32 | 416,899 | 416,900 | 417,367 | [417,827](data/family-24/period-1212/SevenC2.lean) |
| [C3](data/family-24/period-1212/NextC3/plate.png) | 232 | 87 | 319 | 987 | 462,799 | 462,800 | 463,460 | [463,920](data/family-24/period-1212/SevenC3.lean) |
| [C4](data/family-24/period-1212/NextC4/plate.png) | 232 | 47 | 279 | 0 | 390,140 | 390,141 | 390,757 | [391,353](data/family-24/period-1212/SevenC4.lean) |
| [C5](data/family-24/period-1212/NextC5/plate.png) | 232 | 36 | 268 | 953 | 336,165 | 336,166 | 336,735 | [337,195](data/family-24/period-1212/SevenC5.lean) |
| [A](data/family-24/period-1212/NextA/plate.png) | 240 | 24 | 264 | 34 | 357,419 | 357,420 | 358,052 | [358,632](data/family-24/period-1212/SevenA.lean) |
| [Cx1](data/family-24/period-1212/NextCx1/plate.png) | 232 | 21 | 253 | 953 | 324,493 | 324,494 | 325,063 | [325,523](data/family-24/period-1212/SevenCx1.lean) |
| [Min1x1](data/family-24/period-1212/NextMin1x1/plate.png) | 235 | 33 | 268 | 84 | 355,023 | 355,024 | 355,608 | [356,076](data/family-24/period-1212/SevenMin1x1.lean) |
| [Min2x1](data/family-24/period-1212/NextMin2x1/plate.png) | 235 | 47 | 282 | 1309 | 463,643 | 463,644 | 464,260 | [464,728](data/family-24/period-1212/SevenMin2x1.lean) |
| [Min3x1](data/family-24/period-1212/NextMin3x1/plate.png) | 235 | 71 | 306 | 815 | 399,777 | 399,778 | 400,406 | [401,068](data/family-24/period-1212/SevenMin3x1.lean) |

**C** extends its 232 letters by `LLRLRLRLRRRRRRLRRLLR`. The resulting 357-letter rule selects split $(3,11,1)$, order 953, with displacement $(-2,-2)$. The 252-letter suffix works unchanged at all seven references. [Trace](data/family-24/period-1212/NextC/trace.csv) · [Onset window](data/family-24/period-1212/NextC/window.csv) · [Blank proof](data/family-24/period-1212/NextC.lean)

**Cx1** adds `LLRLRLRLRRRRRRLRRLLLL`. Its last four Ls can be supplied by wrapping to the front of each rule. [WrittenCx1](data/family-24/period-1212/WrittenCx1.lean) proves the seven shortened words with **249 written suffix letters** and lengths **318, 324, 330, 336, 342, 348 and 354**. [Shortest cyclic spellings](data/family-24/period-1212/written.csv) refer to the specified histories. For arbitrary right padding use the entire unwrapped suffix.

To test minimality we enumerated all 21-letter continuations of the seven 232-letter suffixes, the old A and the three shortest A continuations. Each tree covers 2,097,152 strings. C alone succeeds within this budget. Its depth-20 solution accounts for two strings, and Cx1 for a third. Thus 20 is the minimum over the seven shortest retained roots. Other starting suffixes, wrapped words and other entrances are outside that bound. The longer continuations in the table above are upper bounds.

| Tree | Depth | Period 1,372 | Period 956 | Needs another letter | Period-956 prefixes |
|---|---:|---:|---:|---:|---:|
| [uCd21](data/family-24/period-1212/uCd21.csv) | 21 | [3](data/family-24/period-1212/uCd21success.csv) | 123 | 2,097,026 | [54](data/family-24/period-1212/uCd21out.csv) |
| [uB1d21](data/family-24/period-1212/uB1d21.csv) | 21 | [0](data/family-24/period-1212/uB1d21success.csv) | 33 | 2,097,119 | [18](data/family-24/period-1212/uB1d21out.csv) |
| [uC1d21](data/family-24/period-1212/uC1d21.csv) | 21 | [0](data/family-24/period-1212/uC1d21success.csv) | 18 | 2,097,134 | [2](data/family-24/period-1212/uC1d21out.csv) |
| [uC2d21](data/family-24/period-1212/uC2d21.csv) | 21 | [0](data/family-24/period-1212/uC2d21success.csv) | 7 | 2,097,145 | [4](data/family-24/period-1212/uC2d21out.csv) |
| [uC3d21](data/family-24/period-1212/uC3d21.csv) | 21 | [0](data/family-24/period-1212/uC3d21success.csv) | 4 | 2,097,148 | [4](data/family-24/period-1212/uC3d21out.csv) |
| [uC4d21](data/family-24/period-1212/uC4d21.csv) | 21 | [0](data/family-24/period-1212/uC4d21success.csv) | 1 | 2,097,151 | [1](data/family-24/period-1212/uC4d21out.csv) |
| [uC5d21](data/family-24/period-1212/uC5d21.csv) | 21 | [0](data/family-24/period-1212/uC5d21success.csv) | 17 | 2,097,135 | [2](data/family-24/period-1212/uC5d21out.csv) |
| [uAd21](data/family-24/period-1212/uAd21.csv) | 21 | [0](data/family-24/period-1212/uAd21success.csv) | 16 | 2,097,136 | [8](data/family-24/period-1212/uAd21out.csv) |
| [uMin1d21](data/family-24/period-1212/uMin1d21.csv) | 21 | [0](data/family-24/period-1212/uMin1d21success.csv) | 9 | 2,097,143 | [6](data/family-24/period-1212/uMin1d21out.csv) |
| [uMin2d21](data/family-24/period-1212/uMin2d21.csv) | 21 | [0](data/family-24/period-1212/uMin2d21success.csv) | 1 | 2,097,151 | [1](data/family-24/period-1212/uMin2d21out.csv) |
| [uMin3d21](data/family-24/period-1212/uMin3d21.csv) | 21 | [0](data/family-24/period-1212/uMin3d21success.csv) | 6 | 2,097,146 | [4](data/family-24/period-1212/uMin3d21out.csv) |

All 104 [competing prefixes](data/family-24/period-1212/competitors.csv) match the 21-right-turn family. The [classifier](data/family-24/period-1212/identify.cpp) checks both ordered blocks and the protected counts after full onset. The second aligned start is necessary in 4 cases. None selects the balanced split $(8,7,6)$ that would halve the period to 478.

## Exchanging two excursions

[Exchange.criterion](data/family-24/period-1212/Exchange.lean) gives necessary and sufficient conditions for two specified closed walks to run in reverse order from the same starting position, heading and prior counts. The two rules may have different lengths. Walks may repeat cells or share parts of their interiors.

1. Check the direction out of the common starting cell at the start of each walk in the new order. The incoming headings may differ.
2. At each remaining departure cell compare the letters used in its two intervals of departure ranks. Moving a walk later shifts the interval forward by the other walk's visits to that cell. Moving it earlier shifts it back. Each rule reads the ranks modulo its own length.
3. After both walks the counts agree by addition. If the two exit turns give the same direction, `Exchange.reunion` gives equal position, heading and unreduced departure counts on the entire grid after the exit.

[TwoWalks](data/family-24/period-1212/TwoWalks.lean) applies this to the 332-letter versions of C1 and C3 from the [earlier comparison](PERIOD1132.md#two-excursions-in-either-order). At move 276,085 both arrive at $(3,-8)$ facing west. Walks of 8 and 648 moves trade places. At the common cell, ranks 324 through 326 read LRR versus RRL. The shared interior cells $(3,-9)$ and $(4,-10)$ read LLL and LL respectively. At **276,742** both have left to the south and reached $(3,-9)$ with matching counts. Future reads can still distinguish the words. [Step through the example](https://lcww1.github.io/turmite-highway-atlas/period1132.html#exchange17).

## All 1,170 orders at reference sixteen

For $0\le a\le 11$, $0\le b\le 12$, $0\le c\le 14$, index each split by $j=195a+15b+c$. Its partner $(11-a,12-b,14-c)$ has index $2339-j$. The smaller index names their order. Each of the **1,170** cyclic traversals has its own identifier, onset window, plate and Lean proof. Five orders had prior witnesses, leaving 1,165 to find. This completes **4,459 orders at references five through sixteen** for this drawing. The shared constructions also cover seven of the 1,456 orders at seventeen and eight of the 1,785 at eighteen.

[All1212.every_order](data/family-24/period-1212/All1212.lean) proves that **every one of the 2,340 phases occurs at every rule length from 399**, starting from blank with a primitive word. Its companion `any_payload` embeds any $k$ free binary choices, yielding at least $2^k$ different primitive rules of length $400+k$ for each cyclic order.

The [selected rules](data/family-24/period-1212/fixed16.csv) have lengths 141 to 399. Path onsets range from 16,154 to 247,645 and aligned entrances from 17,051 to 248,590. Only [order 251](data/family-24/period-1212/Ref16x251/plate.png) needs 399 letters to reproduce its recorded history. Seven orders have an [isolated shorter spelling](data/family-24/period-1212/lengths.csv) below their continuous range. Other blank histories may lower the common bound.

Every [measured trajectory](data/family-24/period-1212/visits.csv) has 181 trips through the protected region before the last 171 approach moves. All agree on the separate inlet and exit totals, 1,107 agree on the multiset of pairs and 718 follow the prescribed inlet order. These are observations of the chosen witnesses. The exchange theorem tests individual pairs of walks. The counts alone do not imply an exchange. [Approach records](data/family-24/period-1212/gates.csv) · [Exterior counts](data/family-24/period-1212/collar.csv)

The [discovery ledger](data/family-24/period-1212/runs.csv) records 145,212,416 sampled trials in addition to the prior rows. The [reference-eighteen ledger](data/family-24/period-1212/shared-runs.csv) has 12,582,912 trials. Sampling may revisit a word and has finite time and space limits. Independent replay checks the [selected sources](data/family-24/period-1212/sources.csv). Only the complete continuation trees support the negative results above.

## Reproduction

Use Python 3.12 or later with assertions enabled and C11 and C++17 compilers. From the atlas root run

~~~sh
atlas="$PWD"
study="$atlas/data/family-24/period-1212"
python3 -B tools/verify_period1212.py --blank --jobs 4
python3 -B tools/evidence.py 1212/251
python3 -B data/family-24/realisation/target.py 16 1 3 11 --length 399
~~~

The verifier checks the stored tree partitions and with `--blank` independently replays each witness, every deferred prefix and the competing entrances. To repeat the full enumerations including branches that requested another letter, run the optional `tree` command below. It uses a scalar implementation throughout and may take many hours. The recorded searches used a scalar or interleaved CPU walk at depths 27 and 28. From depth 29, [a reversible Metal walk](data/family-24/period-1212/front.mm) hands every possible entrance, border and deadline to the scalar walker. All raw targets satisfy the [local filter](data/family-24/period-1212/filter17.py). On the earlier A tree the two methods agreed on all 497 deferred records after scalar replay. The GPU also recovered all seven [positive controls](data/family-24/period-1212/controls.py). The [folding script](data/family-24/period-1212/foldtree.py) checks the coverage weights and replays the saved GPU deferrals.

~~~sh
python3 -B "$study/replicate1212.py" tree tree-replay 6
python3 -B "$study/replicate1212.py" accelerated gpu-replay 6
python3 -B "$study/replicate1212.py" metal sample-replay 6
~~~

The last two commands need Metal on macOS. The accelerated run repeats the reference-seventeen GPU trees and controls. The last command repeats the optional discovery samples. Use fresh directories. In a fresh scratch checkout of [TurmiteLean at 56b2de76](https://github.com/lcww1/turmite-lean/tree/56b2de7639d43bfc49d7fc929bc225a9afd0a76f), run `sh "$study/build.sh" 4` with Lean 4.34.1. This regenerates the sources, compares them and replays the [modules](data/family-24/period-1212/modules.txt) in the [kernel](data/family-24/period-1212/kernel.txt). The validated Golly bridge covers words up to eight letters. The long words here use separate native implementations.

[Universal reachability from blank](OPEN_PROBLEMS.md#op-04--can-every-order-in-the-24-edge-family-start-from-blank) remains open.
