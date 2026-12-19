# Eight highways, seven free letters and all 1,456 orders at reference seventeen

[Open the atlas](https://lcww1.github.io/turmite-highway-atlas/period1292.html) · [Build the eight words](https://lcww1.github.io/turmite-highway-atlas/period1292.html#shared) · [Explore the exchanges](https://lcww1.github.io/turmite-highway-atlas/period1292.html#exchange) · [Data and Lean proofs](data/family-24/period-1292)

All twelve [previous shared suffixes](PERIOD1212.md) extend to reference nineteen, period **1,452**. At reference sixteen a 301-letter beginning permits **all 128 choices** of the last seven letters, always reaching order 1,030. At reference seventeen all **1,456 orders** now have primitive blank-start witnesses.

## One suffix for eight highways

For reference $n$ from 12 to 19, take six copies of $L^{n-2}RL$ and remove the final three letters. Attach a suffix of length $s$, followed by any number $k$ of right turns. Each theorem linked in the last column proves that the resulting $6n-3+s+k$ letter word is primitive and reaches a highway from blank for every $k \ge 0$. The eight least periods are **892, 972, 1,052, 1,132, 1,212, 1,292, 1,372 and 1,452**. Read the [selected suffixes](data/family-24/period-1292/eighth.csv) after the first 111 letters of each word.

| Plate | Kept | Added | Suffix | Written | Order | Path | Pose | Full | Proof starts |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| [C](data/family-24/period-1292/NineteenC/plate.png) | 252 | 77 | 329 | 329 | 196 | 484,745 | 484,746 | 484,746 | [485,048](data/family-24/period-1292/EightC.lean) |
| [Cx1](data/family-24/period-1292/NineteenCx1/plate.png) | 253 | 59 | 312 | 312 | 1,098 | 475,554 | 475,555 | 476,136 | [476,632](data/family-24/period-1292/EightCx1.lean) |
| [C5](data/family-24/period-1292/NineteenC5/plate.png) | 268 | 93 | 361 | 361 | 1,406 | 615,922 | 615,923 | 616,663 | [617,038](data/family-24/period-1292/EightC5.lean) |
| [C2](data/family-24/period-1292/NineteenC2/plate.png) | 275 | 66 | 341 | 341 | 39 | 404,491 | 404,492 | 405,162 | [405,546](data/family-24/period-1292/EightC2.lean) |
| [A](data/family-24/period-1292/NineteenA/plate.png) | 264 | 42 | 306 | [305](data/family-24/period-1292/Cut19A.lean) | 827 | 576,653 | 576,654 | 577,387 | [577,746](data/family-24/period-1292/EightA.lean) |
| [C3](data/family-24/period-1292/NineteenC3/plate.png) | 319 | 32 | 351 | [350](data/family-24/period-1292/Cut19C3.lean) | 36 | 576,880 | 576,881 | 577,549 | [578,165](data/family-24/period-1292/EightC3.lean) |
| [C4](data/family-24/period-1292/NineteenC4/plate.png) | 279 | 39 | 318 | [317](data/family-24/period-1292/Cut19C4.lean) | 287 | 408,446 | 408,447 | 409,355 | [409,731](data/family-24/period-1292/EightC4.lean) |
| [Min2x1](data/family-24/period-1292/NineteenMin2x1/plate.png) | 282 | 88 | 370 | [369](data/family-24/period-1292/Cut19Min2x1.lean) | 52 | 564,759 | 564,760 | 565,556 | [566,044](data/family-24/period-1292/EightMin2x1.lean) |
| [Min3x1](data/family-24/period-1292/NineteenMin3x1/plate.png) | 306 | 50 | 356 | [354](data/family-24/period-1292/Cut19Min3x1.lean) | 862 | 595,033 | 595,034 | 595,723 | [596,107](data/family-24/period-1292/EightMin3x1.lean) |
| [C1](data/family-24/period-1292/NineteenC1/plate.png) | 275 | 61 | 336 | [331](data/family-24/period-1292/Cut19C1.lean) | 0 | 461,989 | 461,990 | 462,642 | [463,274](data/family-24/period-1292/EightC1.lean) |
| [B1](data/family-24/period-1292/NineteenB1/plate.png) | 293 | 37 | 330 | 330 | 504 | 632,637 | 632,638 | 633,242 | [633,738](data/family-24/period-1292/EightB1.lean) |
| [Min1x1](data/family-24/period-1292/NineteenMin1x1/plate.png) | 268 | 76 | 344 | [343](data/family-24/period-1292/Cut19Min1x1.lean) | 1,149 | 570,756 | 570,757 | 571,424 | [571,816](data/family-24/period-1292/EightMin1x1.lean) |

**C** keeps 252 letters and adds 77. Its [440-letter rule](data/family-24/period-1292/NineteenC.lean) reaches order 196. **Cx1** keeps 253 and adds 59. Its [423-letter rule](data/family-24/period-1292/NineteenCx1.lean) reaches order 1,098. This keeps the four final left turns previously available by cyclic reading.

**A** is the shortest selected construction. Its 306 letters allow arbitrary right padding. A [305-letter version](data/family-24/period-1292/Cut19A.lean) uses one cyclic read, giving rule lengths 374, 380, 386, 392, 398, 404, 410 and 416. The [written lengths](data/family-24/period-1292/written.csv) minimize the spelling of each recorded history at the same starting phase. Other histories could improve these bounds.

Clocks count physical moves from blank for the unpadded, unwrapped words. Path compares positions up to translation. Pose adds heading and full adds the colour read before departure. Independent replay measures the earliest onsets. Lean proves propagation and least period from the aligned entrance. [C trace](data/family-24/period-1292/NineteenC/trace.csv) · [C window](data/family-24/period-1292/NineteenC/window.csv) · [Cx1 trace](data/family-24/period-1292/NineteenCx1/trace.csv) · [Cx1 window](data/family-24/period-1292/NineteenCx1/window.csv)

### How many new letters are necessary?

The [branching walk](data/family-24/period-1292/tree.cpp) explores both choices at each first request for an unspecified turn. It compares unreduced departure counts across the forward region. At a deadline, the [second pass](data/family-24/period-1292/resolve.cpp) checks every translated ray of a competing highway or resumes branching. A terminal prefix of length $j$ represents $2^{d-j}$ complete strings at depth $d$. None of the following trees contains a target entrance.

| Root | Depth | Needs another letter | Period 1,012 strings | Competing prefixes |
|---|---:|---:|---:|---:|
| [C](data/family-24/period-1292/uCd24.csv) | 24 | 16,777,147 | 69 | [32](data/family-24/period-1292/uCd24out.csv) |
| [Cx1](data/family-24/period-1292/uCx1d24.csv) | 24 | 16,777,125 | 91 | [47](data/family-24/period-1292/uCx1d24out.csv) |
| [C5](data/family-24/period-1292/uC5d21.csv) | 21 | 2,097,152 | 0 | [0](data/family-24/period-1292/uC5d21out.csv) |
| [C2](data/family-24/period-1292/uC2d21.csv) | 21 | 2,097,152 | 0 | [0](data/family-24/period-1292/uC2d21out.csv) |
| [A](data/family-24/period-1292/uAd21.csv) | 21 | 2,097,152 | 0 | [0](data/family-24/period-1292/uAd21out.csv) |
| [C3](data/family-24/period-1292/uC3d21.csv) | 21 | 2,097,152 | 0 | [0](data/family-24/period-1292/uC3d21out.csv) |
| [C4](data/family-24/period-1292/uC4d21.csv) | 21 | 2,097,152 | 0 | [0](data/family-24/period-1292/uC4d21out.csv) |
| [Min2x1](data/family-24/period-1292/uMin2x1d21.csv) | 21 | 2,097,152 | 0 | [0](data/family-24/period-1292/uMin2x1d21out.csv) |
| [Min3x1](data/family-24/period-1292/uMin3x1d21.csv) | 21 | 2,097,143 | 9 | [6](data/family-24/period-1292/uMin3x1d21out.csv) |
| [C1](data/family-24/period-1292/uC1d21.csv) | 21 | 2,097,090 | 62 | [28](data/family-24/period-1292/uC1d21out.csv) |
| [B1](data/family-24/period-1292/uB1d21.csv) | 21 | 2,097,142 | 10 | [4](data/family-24/period-1292/uB1d21out.csv) |
| [Min1x1](data/family-24/period-1292/uMin1x1d21.csv) | 21 | 2,097,152 | 0 | [0](data/family-24/period-1292/uMin1x1d21out.csv) |

Thus C and Cx1 need at least 25 new letters and each other root at least 22 for this unwrapped entrance test. These are computational lower bounds. The positive extensions are upper bounds. All 117 [competing prefixes](data/family-24/period-1292/competitors.csv) at these depths match the [21-turn family](PERIOD1132.md#why-the-competing-highways-persist). The [classifier](data/family-24/period-1292/identify.cpp) checks both blocks and the protected counts. The period is $56\times19-52=1,012$. The balanced exception is impossible at odd reference length.

## When two excursions trade places

Consider two walks from the same cell that each end on their first return. The [general criterion](data/family-24/period-1212/Exchange.lean) checks outgoing directions and turn letters at the shifted departure ranks of every interior cell. Intersections are allowed. Once the two walks can trade places and their first directions differ, [Hub.exit_iff](data/family-24/period-1292/Hub.lean) shows the exit directions agree exactly when **one of the next two letters changes** at the common cell. [Hub.join](data/family-24/period-1292/Hub.lean) gives identical position, heading and raw departure counts everywhere after the exit.

### A complete seven-letter experiment

Fourteen sampled rules shared a 301-letter beginning and were connected by single exchanges. Enumerating all $2^7$ endings produced a stronger result.

**All 128 primitive words of length 308 reach the same period-1,212 order, 1,030.** All enter at $(8,-20)$ facing south in phase 1,309. The 19 measured entrance clocks range from 161,088 to 182,092. Every one of the 857 equal-clock pairs had identical raw departure counts everywhere at that clock. [SevenBits.every](data/family-24/period-1292/SevenBits.lean) proves the family with a common tape function of the certified clock. The histories require between 306 and 318 letters of the repeated word. Some wrap around.

[All words](data/family-24/period-1292/cube.csv) · [Pair comparisons](data/family-24/period-1292/cube-pairs.csv) · [First returns](data/family-24/period-1292/cube-walks.csv) · [Initial 14](data/family-24/period-1292/group.csv) · [Remaining 114](data/family-24/period-1292/extra.csv)

Let $p_i$ be the parity of the number of Ls through letter $i$ of the ending, starting with $p_0=0$. The code determines the ending, because letter $i$ is L exactly when $p_i$ differs from $p_{i-1}$. Put $k=p_1+\cdots+p_6$.

| $k$ | $p_7$ | Endings | Certified clock | Single exchanges |
|---|---:|---:|---:|---:|
| 2 | 0 | 15 | 161,312 | 20 |
| 2 | 1 | 15 | 163,192 | 20 |
| 3 | 0 | 20 | 161,220 | 30 |
| 3 | 1 | 20 | 161,204 | 30 |

[ParityClass.four](data/family-24/period-1292/ParityClass.lean) proves these four clocks and common entrance counts. The edges come from exhaustive comparison of the walks. Within each row a single exchange occurs **exactly when two adjacent unequal bits among the first six trade places**. All 590 within-row pairs were checked. Such a swap toggles the outer letters of a three-letter window and leaves an L in the middle.

Adjacent swaps can move the ones to any prescribed $k$ positions. Each row has $\binom{6}{k}$ vertices and $5\binom{4}{k-1}$ edges, by choosing a 10 pair and placing the remaining ones. The pattern fails beyond these groups. For example, `LLLRLLL` and `LLLRRLR` have codes `101101 0` and `101110 0`, but enter at 161,200 and 161,232.

### Wider samples

Group distinct reported rules by aligned clock, phase, position and heading. Compare every unordered pair in each group. At each divergence the [comparator](data/family-24/period-1292/twins.cpp) tests whether the next two first-return walks are exchanged in full, checks all interior rank shifts and compares the exits. Resume at the reunion. A direct sequence explains all differences up to the entrance. Connected pairs may also use intermediate observed rules. The [component calculation](data/family-24/period-1292/classes.py) distinguishes this relation from equality of the raw tapes.

| Reference | Groups of two or more | Rules in groups | Pairs | Equal tape | Direct sequence | Connected |
|---|---:|---:|---:|---:|---:|---:|
| [16](data/family-24/period-1292/groups16.csv) | 2,823 | 6,755 | 6,336 | 3,976 | 1,953 | 2,711 |
| [17](data/family-24/period-1292/groups17.csv) | 4,413 | 11,400 | 17,646 | 13,973 | 4,913 | 10,034 |

At sixteen, 1,462 directly explained pairs use one exchange, 430 use two, 38 use three, 14 use four and nine use five. At seventeen the corresponding counts are 3,143, 1,364, 342, 59 and five. Even after connecting through intermediates, 3,939 pairs with equal counts remain unexplained at seventeen. This search can miss exchanges of longer composite walks. The results are for the sampled cohorts. The 128-ending experiment is a separate enumeration.

[Pairs at 16](data/family-24/period-1292/pairs16.csv) · [Walks at 16](data/family-24/period-1292/walks16.csv) · [Components at 16](data/family-24/period-1292/classes16.csv) · [Pairs at 17](data/family-24/period-1292/pairs17.csv) · [Walks at 17](data/family-24/period-1292/walks17.csv) · [Components at 17](data/family-24/period-1292/classes17.csv)

## All 1,456 orders at seventeen

Use $j=224a+16b+c$ for $0\le a\le12$, $0\le b\le13$ and $0\le c\le15$. The complementary split $(12-a,13-b,15-c)$ has index $2911-j$. Take the smaller index for the cyclic order. Seven orders had earlier witnesses. All 1,449 others are now represented as well, giving **5,915 orders at references five through seventeen**.

[All1292.every_order](data/family-24/period-1292/All1292.lean) proves that all 2,912 phases occur from blank at every length from **461**. Its companion `any_payload` gives at least $2^k$ different primitive words of length $462+k$ for each cyclic order. This is a sufficient common bound. Other histories may lower it.

The [chosen words](data/family-24/period-1292/fixed17.csv) range from 151 to 461 letters. Path onsets range from 27,692 to 365,347 moves and aligned entrances from 28,833 to 366,312. Orders 343 and 1,448 set the common bound. Order 1,432 was the last gap. Its [422-letter rule](data/family-24/period-1292/Ref17x1432.lean) reaches the repeating [path](data/family-24/period-1292/Ref17x1432/plate.png) at 365,347 and the aligned entrance at 366,312. The [length table](data/family-24/period-1292/lengths.csv) also records isolated shorter spellings. Of the [approaches](data/family-24/period-1292/visits.csv), 1,452 make 193 trips into the protected region and four make 195. Across both groups, 1,366 preserve the prescribed multiset of inlet and exit pairs and 656 follow the exact inlet order. [Both phases](data/family-24/period-1292/gates.csv) · [Exterior counts](data/family-24/period-1292/collar.csv)

The [reference-seventeen search](data/family-24/period-1292/runs.csv) used 343,612,416 trials beyond the older records. The [shared suffix search](data/family-24/period-1292/shared-runs.csv) used 17,825,792. Both may revisit words. Sampling has finite time and spatial limits. The [selected histories](data/family-24/period-1292/sources.csv) were checked independently from blank. A second run reproduced all 14 branching trees and matched every recorded sample digest, including the [last search](data/family-24/period-1292/inputs/median5.heads) that found order 1,432.

## Reproduction

Use Python 3.12 or later with assertions enabled and C11 and C++17 compilers. From the atlas root run

~~~sh
atlas="$PWD"
study="$atlas/data/family-24/period-1292"
python3 -B tools/verify_period1292.py --blank --jobs 4
python3 -B tools/evidence.py 1292/14
python3 -B data/family-24/realisation/target.py 17 0 0 14 --length 461
~~~

With `--blank` the verifier replays the blank witnesses, onset windows, deferred branches, competing highways and equal-clock groups. The optional first command below repeats the complete branching searches. The second reproduces discovery samples on macOS with Metal. Use fresh output directories.

~~~sh
python3 -B "$study/replicate1292.py" tree tree-replay 6
python3 -B "$study/replicate1292.py" metal sample-replay 6
~~~

In a fresh scratch checkout of [TurmiteLean at 56b2de76](https://github.com/lcww1/turmite-lean/tree/56b2de7639d43bfc49d7fc929bc225a9afd0a76f), run `sh "$study/build.sh" 4` with Lean 4.34.1. This regenerates the certificate sources, compares them and replays the [modules](data/family-24/period-1292/modules.txt) in the [kernel](data/family-24/period-1292/kernel.txt). The validated Golly bridge covers words up to eight letters. The long words here use separate native implementations.

[Universal reachability from blank](OPEN_PROBLEMS.md#op-04--can-every-order-in-the-24-edge-family-start-from-blank) remains open.
