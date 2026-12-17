# All 70 period-572 orders from blank

[Compare the walks](https://lcww1.github.io/turmite-highway-atlas/period572.html) · [Build a rule](https://lcww1.github.io/turmite-highway-atlas/realisation.html#target-8-1-4-3) · [Proofs, tables and plates](data/family-24/period-572/)

**Update in v1.45.0** — [The new study](PERIOD652.md) gives every period-572 order at 72 letters, all 120 period-652 orders at 82 letters and an explicit preparation inside the protected region. The tables below retain the v1.44.0 witnesses.

**Every admissible order at reference length eight is realisable from blank.** The [70 selected words](data/family-24/period-572/fixed8.csv) include 68 at 72 letters and 2 at 73 letters. Every order also occurs at every primitive rule length from **132** onwards. [Orders8.every_order](data/family-24/period-572/Orders8.lean) proves the conclusion for all 140 ordered splits, including the chosen phase, a raw entrance and least period 572.

The reference length sets the two-block pattern. A carrier is the literal L/R word run from the blank grid. A common length means there is a separate primitive word of that length for each order. The shortest common lengths and the least eventual thresholds remain open.

| Reference | Least period | Cyclic orders | Selected carrier lengths | Every length from |
|---:|---:|---:|---|---:|
| 5 | 332 | 4 | [43](data/family-24/period-492/Orders5.lean) | [174](data/family-24/realisation/AllFour.lean) |
| 6 | 412 | 15 | [53](data/family-24/period-572/Orders6.lean) | [108](data/family-24/period-412/AllFifteen.lean) |
| 7 | 492 | 36 | [64](data/family-24/period-492/Orders7.lean) | [134](data/family-24/period-492/Orders7.lean) |
| 8 | 572 | 70 | [72, 73](data/family-24/period-572/fixed8.csv) | [132](data/family-24/period-572/Orders8.lean) |

The [order uniqueness theorem](data/family-24/period-492/UniqueOrder.lean) and the forced 45-letter prefix imply that a common length for period 572 must be at least 52. A 51-letter word has only six free letters and hence at most 64 possibilities. Shorter words offer even fewer.

The [free-letter construction](data/family-24/period-572/AllTails.lean) supplies each order with at least $2^k$ distinct primitive words of length 133 + $k$ for every $k≥0$. The verifier tests all 17,920 examples at length 141. For the exact construction and the final letter used to prevent a proper power, see [the earlier proof](PERIOD492.md#choosing-free-letters). The [individual prefixes](data/family-24/period-572/bounds.csv) may come from different words than the short examples.

### The last two orders

The final two gaps shared $c=3$. Changing the first block leaves this count unchanged. At eight a split has index $j=35a+7b+c$. An order uses the smaller of $j$ and $139-j$, starting at zero.

| Order | Phases | Letters | Path onset | Pose onset | Full read | Proof clock |
|---:|---|---:|---:|---:|---:|---:|
| 59 | (1, 3, 3) and (2, 1, 3) | 73 | [95,382](data/family-24/period-572/Small73x95382/plate.png) | 95,383 | 95,676 | [95,839](data/family-24/period-572/Small73x95382.lean) |
| 66 | (1, 4, 3) and (2, 0, 3) | 73 | [65,319](data/family-24/period-572/Small73x65319/plate.png) | 65,320 | 65,616 | [65,758](data/family-24/period-572/Small73x65319.lean) |

The selected [last pair](https://lcww1.github.io/turmite-highway-atlas/period572.html#pick-66) takes 298 and 274 moves. Its rule is

```text
LLLLLLRLLLLLLLRLLLLLLLRLLLLLLLRLLLLLLLRLLLLLLLRLLLRRRLLLLLRRLLLRRLLRLLRRR
```

The [complete roster](data/family-24/period-572/roster8.csv) contains 169 period-572 words. The [two-phase table](data/family-24/period-572/gates.csv) records both earlier positions, physical headings, clocks and forward entrances for every checked word. Measurements start at the origin facing north. The diagram rotates the entrance to face east.

### The missing order at 53 letters

The [previous screen](data/family-24/period-492/proposals.csv) found 14 orders at this length. The missing one was $(0,2,1)$ paired with $(1,0,3)$. The new witness enters through $(1,0,3)$ facing north at $(-101,-17)$ after **2,075,798** moves, beyond the earlier 1.7 million clocks. The path onset is 2,075,473, the pose onset 2,075,474 and the full-read onset 2,075,690.

```text
LLLLRLLLLLRLLLLLRLLLLLRLLLLLRLLLLLLRLRLRRLRLLLLLLRLLL
```

[Plate](data/family-24/period-572/Small53x2075473/plate.png) · [Lean proof](data/family-24/period-572/Small53x2075473.lean) · [All 15 words](data/family-24/period-572/fixed6.csv) · [Combined theorem](data/family-24/period-572/Orders6.lean)

The earlier 14 rules supply the other orders. The improvement from 54 to 53 letters concerns the common length. Every individual determination here belongs to the existing 24-edge drawing. The period-572 results are new blank determinations relative to [v1.43.0](https://github.com/lcww1/turmite-highway-atlas/tree/v1.43.0/data/family-24). Seeded traversals were previously known. We make no global priority claim.

## The last approach works for all reference lengths

Fix $n≥5$, put $m=n-2$ and work in a local frame with the entrance at the origin facing east. The two blocks have 29 right turns each. A split $d=(a,b,c)$ satisfies

$$
0≤a≤n-5,\qquad 0≤b≤n-4,\qquad 0≤c≤n-2.
$$

Its partner is $(n-5-a,n-4-b,n-2-c)$. The first block lasts $28(n-2)+66+8(a+b+c)$ moves. Swapping blocks preserves the cyclic traversal. At eight the [classification](data/family-24/Orders.lean) gives $4·5·7=140$ splits and 70 orders. A complete repeat advances by $(2,2)$.

We work with **unwrapped departure counts** before a physical step. A site has count 12 after twelve departures, even when its displayed colour is zero. The fixed prefix $K=6n-3$ is taken from the cyclic spelling of $L^{n-2}RL$. A carrier word is compatible if its cyclic spelling agrees on these first $K$ letters.

The [three-cell readout](data/family-24/period-412/Readout.lean) identifies the split at an entrance. For eight the three equations are

$$
a=26-g(-4,-3),\quad b=27-g(-2,-5),\quad c=6-g(3,-3).
$$

These equations alone cannot certify an entrance. We check the required counts on all thirteen forward rays, including the required zeroes. The new result describes exactly how every other site changes with the split.

### Three squares account for every change

[Stencil.lean](data/family-24/period-572/Stencil.lean) proves a cell-by-cell formula for the entire protected region, for every admissible $n,a,b,c$. For each square, subtract the indicated parameter from **each of its four sites**.

| Parameter | Horizontal coordinates | Vertical coordinates |
|---|---|---|
| $a$ | −4, −3 | −3, −2 |
| $b$ | −2, −1 | −5, −4 |
| $c$ | 2, 3 | −3, −2 |

The squares are disjoint. All other protected sites have counts independent of the split. To evaluate the [coefficient table](data/family-24/period-572/field.csv), multiply the factor by $n$, subtract the signed constant and then subtract the named parameter, if present. Every unlisted protected site must have count zero. Sites behind the protected region are unrestricted.

The full entrance has 39 potentially nonzero sites. The earlier target for the short approach has just 35. Adding up the table gives

| History | Departures on the protected rays |
|---|---:|
| Full entrance | $86n-101-4(a+b+c)$ |
| Start of the short approach | $74n-80-4(a+b+c)$ |

The difference is exactly $12n-21$. [Mass.lean](data/family-24/period-572/Mass.lean) proves both sums by adding the cell formulas. The public verifier independently checks the coefficients and the sums. They count departures on the protected rays only. The approach from blank can also visit many cells outside them.

### Why there are two possible approaches

At a known head position and heading the previous cell is one step behind. If its count is $j>0$, then the previous departure read rank $j-1$. As long as this rank lies below $K$, the compatible prefix fixes its turn. Undoing that turn recovers the earlier heading. [Peel.lean](data/family-24/period-572/Peel.lean) proves this equivalence in both directions, including batches of whole square circuits. [Rays.lean](data/family-24/period-572/Rays.lean) supplies the 23 local counts used in the reduction.

[Peel.two_gates](data/family-24/period-572/Door.lean) stops when the preceding site would lie outside the protected region. Here are the two possibilities, in the same frame as the full entrance.

| First split | Earlier pose | Exact moves to entrance | At eight |
|---|---|---:|---:|
| $c<n-2$ | (2, −3) facing north | $12n-21$ | 75 |
| $c=n-2$ | (−3, −4) facing north | $16n-11$ | 117 |

At eight, 120 phases use the short route and 20 use the long one. These lengths measure the final approach to a specified entrance. They do not measure the entire transient from blank.

[Peel.change_phase](data/family-24/period-572/OneGate.lean) proves that following one more block gives the other phase in the translated frame. For an order we may therefore choose the phase with the smaller $c$, breaking ties arbitrarily. This always permits the short route.

### A precise remaining construction problem

[Peel.construct](data/family-24/period-572/Stencil.lean) gives a necessary and sufficient test. A compatible word realises the requested aligned walk from blank exactly when its orbit reaches the short-route pose with the corresponding 35-site target and the required empty rays in some translated and rotated frame. The [itinerary criterion](data/family-24/period-492/Itinerary.lean) then lets us work with turn requests instead of guessing a rule length first.

The remaining task is to build such a path for arbitrary $n$ and split. The local proof completes a path after it reaches this earlier target. It does not construct the prefix of the path from the blank origin. Existence for all larger reference lengths remains open. This is also distinct from asking whether the original $n$-letter word itself selects the order.

### When can the entrance occur?

The [first free read](data/family-24/realisation/FirstLetter.lean) occurs at clock $F=1034$ for five, $2112$ for six and $268n-231$ for $n≥7$. It reads rank $K$. The final approach and the entire highway use only ranks below $K$. Thus the first free read must occur **before** the earlier pose. If the approach takes $D$ moves and the full entrance clock is $T$, [Peel.earliest](data/family-24/period-572/Timing.lean) proves

$$T>F+D.$$

At eight, $F=1913$, so the earliest possible full entrance is bounded below by 1,989 on the short route and 2,031 on the long one. [Peel.encode](data/family-24/period-572/Timing.lean) also removes the last $D$ moves from the [earlier width bound](data/family-24/period-492/ClockBound.lean). At most $K+\lceil (T-D-F)/4\rceil$ prefix letters are needed to preserve that approach. Arbitrary free letters and one final letter for primitivity can follow.

For eight, two independent finite enumerations sharpen the lower bound to **3,501**. [Python](data/family-24/period-572/early.py) and [C++](data/family-24/period-572/branches.cpp) explored all choices at the first use of each free rank through move 3,500 inclusive. They traversed the branches in opposite orders and agreed on all [branch counts](data/family-24/period-572/early.csv), including 531,894 terminal prefixes, 69 free ranks at most and 94,345,546 moves after sharing common prefixes. No state passed the two fixed-site filters and the three split ranges together. Every compatible cyclic word follows some branch, regardless of length. This additional exclusion is computational. All these bounds concern full raw entrances, so a repeating path may start earlier.

## Search and verification

The first four [searches](data/family-24/period-572/screen.csv) tested every compatible primitive 72-letter word. Of the $2^{27}$ possible suffixes, just one repeats the eight-letter reference word. The other **134,217,727** yielded 1,564 positive matches across 68 cyclic orders within the stated time limits. The [pilot](data/family-24/period-572/pilot.csv) supplied 27 orders, the [second set](data/family-24/period-572/middle.csv) reached 62 and the [first pass](data/family-24/period-572/first68.csv) reached 68. Further searches extended the clocks and varied the carrier length. No failure to match within a time limit is a proof of absence.

| Search | Reference | Letters | Clocks tested per word | Words | Positive records | Sparse reruns |
|---|---:|---:|---:|---:|---:|---:|
| pilot | 8 | 72 | 176,000 | 4,194,304 | 62 | 0 |
| light | 8 | 72 | 101,000 | 31,457,158 | 335 | 0 |
| heavy | 8 | 72 | 131,000 | 31,457,402 | 332 | 13,730 |
| further | 8 | 72 | 134,000 | 67,108,863 | 835 | 34,223 |
| sixA | 6 | 53 | 3,600,000 | 262,144 | 22 | 6,923 |
| sixB | 6 | 53 | 4,800,000 | 262,144 | 29 | 8,268 |
| deeper | 8 | 72 | 480,000 | 12,582,912 | 388 | 51,043 |
| next | 8 | 72 | 406,000 | 12,582,912 | 366 | 43,969 |
| extra | 8 | 73 | 112,000 | 8,388,608 | 110 | 438 |
| broad | 8 | 73 | 112,000 | 50,331,648 | 527 | 2,650 |

The [positive records](data/family-24/period-572/proposals.csv) include 2,662 distinct words at eight. Repeated visits to the same rule at different deadlines appear separately. The [sparse reruns](data/family-24/period-572/boundary.csv) rechecked all 161,244 exits from the dense simulator and found no further matches. The [reduced detector](data/family-24/period-572/gate.cpp) tests the earlier target specifically for $c=3$. It predicts the full entrance 75 moves later. The [control comparison](data/family-24/period-572/gate_audit.py) checks all 2,662 positive period-572 words. It recovered all 65 cases with $c=3$.

The [kernel replay](data/family-24/period-572/kernel.txt) covers **264 modules**, comprising 184 direct witnesses, 70 individual bounds, two combined order proofs, one free-letter construction and seven general results. Dependencies reported by Lean come only from `propext`, `Classical.choice` and `Quot.sound`. The earliest path, pose and full-read clocks are computational measurements checked by reverse and forward replays. Lean proves the blank approach and infinite continuation at the stated proof clock. The supplementary records leave the main catalogue totals unchanged.

## Reproduction

Use Python 3.10 or newer with assertions enabled, C11 and C++17. Set `atlas` to the absolute path of this checkout. Run the examples in fresh scratch space.

```sh
set -eu
base="$atlas/data/family-24"
lib="$base/realisation"
prior="$base/period-492"
src="$base/period-572"
python3 -B "$atlas/tools/verify_period572.py" --blank
python3 -B "$lib/target.py" 6 0 2 1 --length 53
python3 -B "$lib/target.py" 8 1 3 3 --length 73
python3 -B "$src/approach.py" 8 0 0 0
python3 -B "$src/approach.py" 8 3 4 6 --exact-phase
```

The Python approach tool chooses the smaller $c$ unless asked to retain the supplied phase. It checks the computed history against the two-block traversal and prints the last turns into the entrance. The browser [rule builder](https://lcww1.github.io/turmite-highway-atlas/realisation.html) also exports the complete target as JSON. Select **Earlier target** to obtain the short approach. For a given split at a larger reference length, an exported target specifies what a proposed blank trajectory must achieve. Its availability alone gives no witness.

The default verifier checks the tables, generated proof sources, kernel logs, actual approach histories in both phases, traversal identities, onset windows and example words. With `--blank` it also runs the independent C and C++ replays, checks the complete prelude itineraries and repeats both early searches.

### Kernel replay

Change to a clean scratch checkout of [TurmiteLean at 56b2de76](https://github.com/lcww1/turmite-lean/tree/56b2de7639d43bfc49d7fc929bc225a9afd0a76f) using Lean 4.34.1. Keep the shell variables above. Use separate build directories for each edition because several module names are local to a study. Adjust worker counts for memory.

```sh
cp "$base/Orders.lean" "$base/Geometry.lean" "$base/multiplicity/Multiplicity.lean" TurmiteLean/
for mod in CarrierMachine CarrierParts CarrierSound CarrierLift CarrierJoin FreeTurn FirstLetter Reachability Balance Completion
do
    cp "$lib/$mod.lean" TurmiteLean/
done
lake build TurmiteLean.CarrierJoin TurmiteLean.Completion TurmiteLean.FirstLetter
cp "$lib/parts.py" "$lib/small.py" "$lib/compact.py" .
cp "$base/period-412/Readout.lean" .
cp "$prior/Diversity.lean" "$prior/Itinerary.lean" "$prior/ClockBound.lean" .
cp "$src/proof492.py" "$src/combined.py" "$src/payload.py" "$src/recheck.py" .
for mod in Peel Rays Door OneGate Stencil Timing Mass
do
    cp "$src/$mod.lean" .
done
lp="$(lake env printenv LEAN_PATH):$PWD"
compiler="$(lake env which lean)"
for mod in Readout Diversity Itinerary ClockBound Peel Rays Door OneGate Stencil Timing Mass
do
    LEAN_PATH="$lp" "$compiler" -s 262144 "$mod.lean" -o "$mod.olean" >"$mod.log" 2>&1
done
python3 -B proof492.py "$src" 4 roster6.csv roster8.csv bounds.csv
python3 -B combined.py "$src"
python3 -B payload.py "$src"
for mod in Orders6 Orders8 AllTails
do
    LEAN_PATH="$lp" "$compiler" -s 262144 "$mod.lean" -o "$mod.olean" >"$mod.log" 2>&1
done
while read -r mod
do
    cmp "$mod.lean" "$src/$mod.lean"
done <"$src/modules.txt"
python3 -B recheck.py "$src/modules.txt" 4
```

### Optional discovery runs

These are substantially larger than proof verification. Start with an empty output path. Each scan tests clock zero through one less than its stated limit. Some scans revisit earlier words at a longer horizon. The dense programs report exits from the working rectangle. The sparse rerun starts each exit again from blank. The comparison checks the exact ordered batches, positive records and exit digests.

```sh
python3 -B "$src/repeat.py" raw 8
python3 -B "$src/resolve_edges.py" raw 8
python3 -B "$atlas/tools/verify_period572.py" --raw raw
```

The initial program tracks the full heading. The faster paired implementation alternates horizontal and vertical moves and records the sign on each axis. It agreed with the initial program on the 560 positive examples used for the switch and on all 61 positive controls from the earlier 53-letter search. The validated Golly bridge is restricted to rules with at most eight letters. Its scope excludes these carriers. The independent checks here use C, C++, Python and Lean.
