# A common length for period 572 and all 120 period-652 orders

**Follow-up in v1.46.0.** [The boundary counts can change independently](PERIOD732.md). Two other 82-letter rules found in the search data below give 99 trips from blank at orders 49 and 104. The 347 selected examples in this report are unchanged.

[The 70 orders at eight](https://lcww1.github.io/turmite-highway-atlas/period572.html#pick-59) · [The 120 orders at nine](https://lcww1.github.io/turmite-highway-atlas/period652.html) · [Build a word](https://lcww1.github.io/turmite-highway-atlas/realisation.html#target-9-2-2-3) · [Data and Lean proofs](data/family-24/period-652/)

All 70 orders at reference length eight now have 72-letter rules from blank. All 120 at reference length nine have 82-letter rules. Together with [the earlier results](PERIOD492.md), this gives **245 out of 245** cyclic orders through reference length nine on the [24-edge drawing](FAMILY24.md).

A reference length determines the ordered walk. The word run on the blank grid can be much longer. Each order has its own primitive word at the common length. The last column gives a proved sufficient bound for a separate construction.

| Reference | Least period | Cyclic orders | Common length shown | Every length from |
|---:|---:|---:|---:|---:|
| 5 | 332 | 4 | [43](data/family-24/period-492/Orders5.lean) | [174](data/family-24/realisation/AllFour.lean) |
| 6 | 412 | 15 | [53](data/family-24/period-572/Orders6.lean) | [108](data/family-24/period-412/AllFifteen.lean) |
| 7 | 492 | 36 | [64](data/family-24/period-492/Orders7.lean) | [134](data/family-24/period-492/Orders7.lean) |
| 8 | 572 | 70 | [72](data/family-24/period-652/Direct8.lean) | [132](data/family-24/period-572/Orders8.lean) |
| 9 | 652 | 120 | [82](data/family-24/period-652/Direct9.lean) | [165](data/family-24/period-652/Direct9.lean) |

These are upper bounds. A counting argument gives lower bounds of 52 and 58 for the last two common lengths. The forced openings have lengths 45 and 51. Six additional letters give at most 64 choices and [each word selects just one order](data/family-24/period-492/UniqueOrder.lean).

## Orders 59 and 66 at 72 letters

[v1.44.0](https://github.com/lcww1/turmite-highway-atlas/blob/v1.44.0/PERIOD572.md) supplied 68 primitive 72-letter witnesses and two at 73 letters. Both gaps have $c=3$, preserved by changing phase. We applied the [earlier-target detector](data/family-24/period-652/gate.cpp) at every tested physical move. In the entrance frame the walker must be at $(2,-3)$ facing north with the specified unwrapped counts on the whole protected region. A match predicts an entrance exactly 75 moves later.

| Order | Previous limit | Path onset | Pose onset | Full read | Earlier target | Proof clock |
|---:|---:|---:|---:|---:|---:|---:|
| [59](https://lcww1.github.io/turmite-highway-atlas/period572.html#pick-59) | 134,000 | [243,153](data/family-24/period-652/Small72x243153/plate.png) | 243,154 | 243,419 | 243,507 | [243,582](data/family-24/period-652/Small72x243153.lean) |
| [66](https://lcww1.github.io/turmite-highway-atlas/period572.html#pick-66) | 101,000 | [185,868](data/family-24/period-652/Small72x185868/plate.png) | 185,869 | 185,897 | 186,238 | [186,313](data/family-24/period-652/Small72x185868.lean) |
| 66 | 131,000 | [196,716](data/family-24/period-652/Small72x196716/plate.png) | 196,717 | 196,970 | 197,075 | [197,150](data/family-24/period-652/Small72x196716.lean) |

The earlier deadlines refer to the [previous screens](data/family-24/period-572/screen.csv), which used exclusive upper limits. The three words have shuffled suffix indices 106,983,951, 50,241,039 and 56,585,824 respectively. They were in the earlier search, and each needed more time.

The phase pairs are $(1,3,3)$ and $(2,1,3)$ for order 59, then $(1,4,3)$ and $(2,0,3)$ for order 66. The [three records](data/family-24/period-652/roster8.csv) include exact coordinates and orientations. The [combined table](data/family-24/period-652/fixed8.csv) keeps all 68 earlier 72-letter witnesses and selects the earlier entrance of the two new examples for 66.

[Direct8.every_order](data/family-24/period-652/Direct8.lean) proves that for each of the 140 ordered splits there is a primitive word of length 72 with a blank entrance, the specified ordered walk and least period 572. The two earlier 73-letter witnesses remain available in both the study and the rule builder.

**A striking comparison.** The two new rules for order 66 first enter the protected region at steps 153,058 and 181,215. In their respective local frames they use exactly the same sequence of 85 inlets. All interior movements agree. Seven of the intervals to the next arrival differ, after trips 9, 16, 18, 24, 25, 34 and 61. From the start of trip 25 to the start of trip 26, the first word takes 27,870 moves and the second takes 18.

## Preparing the protected region

Work in the [earlier frame](PERIOD572.md#three-squares-account-for-every-change). Write $m=n-2$ and use a split $d=(a,b,c)$ satisfying

$$
0\le a\le m-3,\quad 0\le b\le m-2,\quad 0\le c\le m-1.
$$

If $c=m$, use the partner. The target is the earlier position $(2,-3)$ facing north, with 35 potentially occupied sites on the thirteen rays. All unlisted protected cells have zero departures. The last $12n-21$ moves from here are forced. This amounts to 75 moves at eight and 87 at nine.

### What can be constructed for arbitrary length?

**The entire interior can be prepared from zero.** Prescribe the inlet for each trip, allowing a return from outside between trips. Within the region every departure follows the forced prefix. A trip stops as soon as the walker steps outside. A return has to leave all protected counts unchanged until it reaches its inlet.

Here is a single schedule that works for every allowed split. The positions are cells just inside the region. The arrows show the heading on arrival. The exit column lists eight boundary crossings separately, using the starting cell of the outgoing step. The table counts trips before the final arrival at $(2,-3)$.

| Inlet | Cell | Direction | Entries | Exit cell | Direction | Exits |
|:--|:--|:--|--:|:--|:--|--:|
| A | (−5, 0) | ↑ | $m+1$ | (−5, 0) | ← | $m$ |
| B | (−4, −3) | ↑ | $2m+2$ | (−4, −3) | ← | $2m+1$ |
| C | (−4, −2) | → | $m+2$ | (−4, −1) | ← | $m+4$ |
| D | (−3, −4) | ↑ | $3m+5$ | (−3, −4) | ← | $3m+4$ |
| E | (−2, −5) | ↑ | $2m+2$ | (−2, −5) | ← | $2m+1$ |
| F | (−1, −5) | ← | $m+1$ | (−1, −5) | ↓ | $m+1$ |
| G | (0, −4) | ← | $m+1$ | (0, −4) | ↓ | $m+1$ |
| H | (2, −3) | ↑ | $m-1$ | (1, −3) | ↓ | $m+1$ |

Read the following lines in order. A power means repeated trips at that inlet. Skip any zero power. Both the [executable schedule](data/family-24/period-652/boundary.py) and [Lean proof](data/family-24/period-652/Load.lean) separate a few runs further to mark the trips that change the route.

$$
\begin{aligned}
&E^m B^m E F^c E D^m B^2 D^2 E G^{m-c}F^{m+1-c}\\
&D^{m-1}B A^{m-1}C^{m-1}B^{a+2}D^2 E^{b+1}D\\
&H^c G^{c+1} C^2 A^2 C B^{m-3-a}D E^{m-2-b}D^m H^{m-1-c}.
\end{aligned}
$$

The schedule shows how changing a parameter moves trips between earlier and later positions. Increasing $a$ moves one B trip forward in the list. Increasing $b$ moves one E trip forward. Increasing $c$ moves an F trip and an H trip earlier and a G trip later. These adjustments preserve even the combined count of each inlet–exit pair. Three trips also change their internal circuit counts. The C trip at the end of the run $C^2 A^2 C$ loses $a$ circuits, the D trip immediately after $B^{m-3-a}$ loses $b$, and the final D trip loses $c$, relative to the zero split.

[Inventory.lean](data/family-24/period-652/Inventory.lean) proves three identities. The number of trips is $12n-11$. The total interior duration is $74n-80-4(a+b+c)$. For **any** nonnegative integer weight assigned to each ordered inlet–exit pair, the total weight is independent of the split. Indicator weights give the individual pair counts.

[Boundary.lean](data/family-24/period-652/Boundary.lean) defines legal interior moves, repeated trips and concatenation. [Match.lean](data/family-24/period-652/Match.lean) proves the final values, including zeros. [Supply.lean](data/family-24/period-652/Supply.lean) proves that a compatible rule which supplies these returns from blank and then reaches H without another intervening protected departure produces the requested aligned highway with least period $80n-68$. This is a **sufficient** schedule. It leaves the exterior path and its rank conflicts to be solved.

### Why the three adjustments have to be planned early

[Lock.lean](data/family-24/period-652/Lock.lean) proves a rigidity result. Suppose the unwrapped departure counts on all protected rays already equal one short target at some time. The head may be anywhere. If the same compatible blank orbit later reaches a short entrance in the same fixed frame, its parameters must be those of the earlier target.

To see why, imagine filling only the count differences between two short targets. The earlier and later counts agree away from the three squares. Monotonicity permits no intervening protected departures there. At the remaining sites every departure rank in the difference calls for a left turn. For each square one cell is decisive.

| Parameter | Decisive cell |
|:--|:--|
| $a$ | (−3, −2) |
| $b$ | (−2, −4) |
| $c$ | (2, −2) |

At each of these cells, for every heading, following left turns either forces a protected departure outside the three squares or stays on a protected four-step circuit that misses the required final pose. Lean checks the four headings and propagates this obstruction for an arbitrary remaining duration. Each decisive cell must therefore retain its original count. The three counts determine the split.

This rules out making a completed short target and then converting it into another by extra circuits in the same frame. It still permits a common *incomplete* preparation, the interleaved construction above and arrivals in a translated frame.

### Why so many receipts agree

[Conservation.lean](data/family-24/period-652/Conservation.lean) allows arbitrary interior trip orders. The hypotheses are a legal sequence of trips in the protected region, a zero initial tape, the specified short target and the correct heading axis on each arrival. In local coordinates an arrival at even $x+y$ is horizontal and an arrival at odd $x+y$ is vertical. This follows for the measured runs because they end at $(2,-3)$ facing north and every move exchanges axes and checkerboard colours.

Assign any nonnegative integer weight $R_y$ to row $y$ and any weight $C_x$ to column $x$. A horizontal arrival contributes $R_y-C_x$ when it turns. A vertical arrival contributes $C_x-R_y$. Consecutive contributions cancel on their common line. Writing $g$ for the final departure counts, the net weight of the inlets minus that of the exits is therefore

$$
\sum_{x,y}(-1)^{x+y}g(x,y)(R_y-C_x).
$$

The sum is finite. Each variable square contributes zero to every row and column balance. Lean proves the general identity and specialises it to the fifteen lines that contain the target. Positive values mean more arrivals than exits.

| Column | −5 | −4 | −3 | −2 | −1 | 0 | 1 | 2 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| Balance | $m+1$ | $2m+2$ | $3m+5$ | $2m+2$ | $-(m+1)$ | $-(m+1)$ | $-(m+1)$ | $m-1$ |

| Row | −5 | −4 | −3 | −2 | −1 | 0 | 1 |
|---|---:|---:|---:|---:|---:|---:|---:|
| Balance | $-m$ | $-(2m+3)$ | $-(2m+1)$ | $m+2$ | $-(m+4)$ | $-m$ | $0$ |

When the trips use only the eight inlets and the eight exits listed above, twelve lines each carry a single type of crossing. Those totals are forced. Two lines mix inlets and exits. If $I$ counts entries and $O$ counts exits with the labels from the table, their constraints are

$$
O_E-I_F=m,\qquad O_D-I_G=2m+3.
$$

Thus conservation alone leaves two unknowns. The observed values $I_F=I_G=m+1$ give the remaining four totals in the table. [Four constructions](PERIOD732.md#what-the-interior-forces) now show that these values can vary.

### What the blank histories show

The [observation table](data/family-24/period-652/visits.csv) uses the first certified phase, changing to the next if the first would require the long approach. Inlet names and clocks were read from the physical histories. The coordinates are then expressed in the frame of that entrance. The two diagrams in each study compare the measured itinerary with the prescribed one, trip by trip.

| Reference | Recorded words | Trips per word | Same inlet sequence | Same inlet–exit pair totals |
|---:|---:|---:|---:|---:|
| 5 | 4 | 49 | 2 | 4 |
| 6 | 15 | 61 | 4 | 15 |
| 7 | 36 | 73 | 10 | 33 |
| 8 | 172 | 85 | 57 | 163 |
| 9 | 120 | 97 | 38 | 117 |

In all 347 examples the eight inlet counts and eight exit counts agree with the table. Exactly 111 use the prescribed sequence and 332 preserve the full pair counts. The remaining 15 show why a unique pairing cannot be required of a general solution.

## Reference nine

At nine the split ranges are 0 to 4, 0 to 5 and 0 to 7. The partner of $(a,b,c)$ is $(4-a,5-b,7-c)$. None of the 240 phases can equal its partner. The zero-based order index is the smaller of $48a+8b+c$ and $239-(48a+8b+c)$. Each two-block repeat advances by $(2,2)$ in the local frame.

[Direct9.every_order](data/family-24/period-652/Direct9.lean) proves all 240 phase choices at length 82 and at every length from 165. The [fixed table](data/family-24/period-652/fixed9.csv) lists 120 distinct primitive words with 120 distinct traversal identifiers. Each record links to its own onset plate and Lean proof in the [interactive study](https://lcww1.github.io/turmite-highway-atlas/period652.html#files652).

### Late additions to the table

| Order | Certified first split | Path onset | Earlier approach | Proof clock |
|---:|---|---:|---:|---:|
| [36](https://lcww1.github.io/turmite-highway-atlas/period652.html#pick-36) | (0, 4, 4) | [25,110](data/family-24/period-652/Small82x25110/plate.png) | 25,588 | [25,675](data/family-24/period-652/Small82x25110.lean) |
| [43](https://lcww1.github.io/turmite-highway-atlas/period652.html#pick-43) | (4, 0, 4) | [32,155](data/family-24/period-652/Small82x32155/plate.png) | 32,864 | [32,951](data/family-24/period-652/Small82x32155.lean) |
| [91](https://lcww1.github.io/turmite-highway-atlas/period652.html#pick-91) | (3, 0, 4) | [33,264](data/family-24/period-652/Small82x33264/plate.png) | 33,678 | [33,765](data/family-24/period-652/Small82x33264.lean) |
| [115](https://lcww1.github.io/turmite-highway-atlas/period652.html#pick-115) | (2, 3, 4) | [29,720](data/family-24/period-652/Small82x29720/plate.png) | 30,154 | [30,241](data/family-24/period-652/Small82x29720.lean) |

The [individual bounds](data/family-24/period-652/bounds.csv) use the maximum departure count reached in the prelude, while respecting the 51 forced letters. Repeating the measured prefix and padding it gives a primitive rule of every sufficiently large length. [Tails9.any_payload](data/family-24/period-652/Tails9.lean) proves that every order has at least $2^k$ distinct primitive realisations at length 166 + $k$ for each nonnegative integer $k$. The release verifier constructs all 30,720 examples at length 174 for $k=8$. These families do not assert that the nine-letter reference word itself selects any specific order.

## Evidence and limits

For each literal word the plate and ordered trace begin at the first full-read onset. The independent C and C++ checks recover the earliest repeating path, pose and full-read clocks and compare a window extending three periods beyond full-read onset. Lean verifies the approach from blank, the entrance at the stated proof clock, the infinite repeat and the least period. The earlier onset clocks are computational measurements.

The new [kernel log](data/family-24/period-652/kernel.txt) covers 253 modules. These comprise 123 individual blank proofs, 120 retained-prefix proofs, two combined order proofs, one free-letter theorem and seven general modules on the preparation. The Lean axiom reports use only the standard `propext`, `Classical.choice` and `Quot.sound`.

The [screen table](data/family-24/period-652/screen.csv) and [filter counts](data/family-24/period-652/filters.csv) separate physical rule tests from GPU flags, dense CPU exits and sparse reruns. A deadline is exclusive. At eight the reduced detector uses the deadline for the predicted full entrance. At nine the CPU checks the full protected history directly.

- At eight we extended 83,886,079 compatible primitive words with deadlines of 332,001 or 310,001. The three witnesses in this report come from that search. All 123,070 dense-grid exits were rechecked from blank on a sparse plane. Other splits recovered by this check are counted separately because the first pass deliberately selects only $c=3$.
- A separate search fixed the first five free letters, `LLRLR`, from the old 73-letter order-59 witness. Among all 4,194,304 72-letter words with that opening through move 780,000, the sole match at $c=3$ was order 3. The 21,038 sparse replays recovered 128 matches at other values of $c$. The [other recovered matches](data/family-24/period-652/other_phases.csv) include these and three from the broad scan. These were observations of other orders and are excluded from the certificate counts.
- At nine the nonoverlapping shuffled ranges cover 1,128,267,776 distinct words at length 82. An additional targeted pass ran all $2^{21}$ endings after the free prefix `RRRRLLLLLL`. The targeted pass and validation controls can overlap the shuffled ranges. There are 6,490 distinct positive words at nine in the [positive records](data/family-24/period-652/proposals.csv).
- The [Metal filter](data/family-24/period-652/filter.mm) tests necessary local counts only. Every candidate, large count and grid exit is replayed on the CPU. The 4,194,304-word pilot gave exactly the same 50 positives with and without filtering, including entry clock, split, location and heading. Dense CPU exits are resolved by a sparse simulation. Finite negative screens make no assertion of permanent absence.

The period-652 blank determinations and the shorter examples for orders 59 and 66 are new relative to [v1.44.0](https://github.com/lcww1/turmite-highway-atlas/tree/v1.44.0/data/family-24). The drawing and seeded traversal family were already known. These supplementary proofs do not change the main catalogue or its drawing count.

**Open problem.** Find a compatible exterior path from blank for arbitrary reference length and split. The schedule supplies an explicit sufficient sequence of returns. The [rank consistency criterion](PERIOD492.md) still has to hold along the exterior portions. Neither the local construction nor the finite examples settle this question.

## Reproduction

Set `atlas` to the absolute path of this release. Use Python 3.10 or later with assertions enabled, C11 and C++17. The first command checks the data, reconstructs generated Lean sources, replays every recorded boundary schedule, repeats the independent simulations and checks the measured onset windows. Omit `--blank` for the shorter audit.

```sh
set -eu
base="$atlas/data/family-24"
lib="$base/realisation"
seven="$base/period-492"
eight="$base/period-572"
src="$base/period-652"
python3 -B "$atlas/tools/verify_period652.py" --blank
python3 -B "$lib/target.py" 8 1 3 3 --length 72
python3 -B "$lib/target.py" 8 1 4 3 --length 73
python3 -B "$lib/target.py" 9 2 2 3 --length 82
python3 -B "$src/boundary.py" 8 1 4 3
python3 -B "$src/boundary.py" 8 1 4 3 --observed
```

The last two commands print the prescribed trips and a measured itinerary. The prescribed schedule also works at other reference lengths, even when no blank rule is known.

### Lean

Use a fresh scratch checkout of [TurmiteLean at 56b2de76](https://github.com/lcww1/turmite-lean/tree/56b2de7639d43bfc49d7fc929bc225a9afd0a76f) with Lean 4.34.1. Keep the variables above. Several studies use the same local module names for different lengths. Keep their builds separate. Adjust the worker count to suit the machine.

```sh
cp "$base/Orders.lean" "$base/Geometry.lean" "$base/multiplicity/Multiplicity.lean" TurmiteLean/
for mod in CarrierMachine CarrierParts CarrierSound CarrierLift CarrierJoin FreeTurn FirstLetter Reachability Balance Completion
do
    cp "$lib/$mod.lean" TurmiteLean/
done
lake build TurmiteLean.CarrierJoin TurmiteLean.Completion TurmiteLean.FirstLetter
cp "$lib/parts.py" "$lib/small.py" "$lib/compact.py" .
cp "$base/period-412/Readout.lean" .
cp "$seven/Diversity.lean" "$seven/Itinerary.lean" "$seven/ClockBound.lean" .
cp "$src/proof492.py" "$src/combine9.py" "$src/free9.py" "$src/recheck.py" .
for mod in Peel Rays Door OneGate Stencil Mass
do
    cp "$eight/$mod.lean" .
done
for mod in Boundary Load Match Inventory Supply Lock Conservation
do
    cp "$src/$mod.lean" .
done
lp="$(lake env printenv LEAN_PATH):$PWD"
compiler="$(lake env which lean)"
for mod in Readout Diversity Itinerary ClockBound Peel Rays Door OneGate Stencil Mass Boundary Load Match Inventory Supply Lock Conservation
do
    LEAN_PATH="$lp" "$compiler" -s 262144 "$mod.lean" -o "$mod.olean" >"$mod.log" 2>&1
done
python3 -B proof492.py "$src" 4 fixed8.csv
python3 -B proof492.py "$src" 4 roster8.csv roster9.csv bounds.csv
python3 -B combine9.py "$src"
python3 -B free9.py "$src"
for mod in Direct8 Direct9 Tails9
do
    LEAN_PATH="$lp" "$compiler" -s 262144 "$mod.lean" -o "$mod.olean" >"$mod.log" 2>&1
done
while read -r mod
do
    cmp "$mod.lean" "$src/$mod.lean"
done <"$src/modules.txt"
python3 -B recheck.py "$src/modules.txt" 4
```

The 68 retained individual proofs at length 72 are dependencies already published in [v1.44.0](https://github.com/lcww1/turmite-highway-atlas/tree/v1.44.0/data/family-24/period-572). The commands regenerate the required ones in the clean build. The [module list](data/family-24/period-652/modules.txt) and [kernel log](data/family-24/period-652/kernel.txt) count the modules published in this study.

### Optional discovery campaigns

Reproducing the large searches is separate from checking the certificates. Use fresh scratch space on a Mac with Metal and the command-line compiler. The supplied filter was run on an Apple M5 Pro. The full screens take substantially longer than verification.

```sh
python3 -B "$src/replicate.py" raw 8
python3 -B "$atlas/tools/verify_period652.py" --raw raw
```

The replay checks candidate records, input batch hashes, exit counts, and the ordered GPU marks. The full raw blank checks and all Lean proofs are CPU-only. The validated Golly bridge supports literal words of one to eight letters. The rules being certified here contain 72 or 82 letters, so Golly was outside its validated range.
