# Four ways to prepare the same highway

[Period 812 in v1.48.0](PERIOD812.md) adds all 280 orders at reference eleven, the second free-read clocks and a [restriction on northbound supply](PERIOD812.md#northbound-supply).

**v1.47.0** · [All 189 period-732 orders are now proved from blank](CENTRAL732.md), with a common sufficient length of 173. [Complete index](data/family-24/central-732/orders.csv) · [Length table](data/family-24/central-732/lengths.csv)

The following study records the first period-732 release. Its coverage, search results and open list refer to v1.46.0.

[Compare the schedules](https://lcww1.github.io/turmite-highway-atlas/period732.html#boundary) · [All 189 orders at ten](https://lcww1.github.io/turmite-highway-atlas/period732.html) · [Index and gaps](data/family-24/period-732/orders.csv) · [Reproduce the results](#reproduction)

**The two inlet counts can vary independently inside the protected region.** We also found two genuine blank starts that change the count at F. Whether a blank start can change G remains open.

| Setting | Entries at F | Entries at G | Evidence |
|---|---:|---:|---|
| Original preparation | $n-1$ | $n-1$ | [Prescribed trips](PERIOD652.md#preparing-the-protected-region) |
| Any short target, with exterior returns prescribed | $n-1$ or $n+1$ | $n-1$ or $n+1$ | [All four combinations in Lean](data/family-24/period-732/Four.lean) |
| One fixed rule with four exterior seeds | Both | Both | [Compiler and replay](data/family-24/period-732/returns.py) |
| Blank starts in the search records | $n-1$ or $n+1$ observed | Only $n-1$ observed | [Exterior census](data/family-24/period-732/census.py) |

Here $n$ is the reference length of the 29-right family. The actual words that reach its highways from blank can be much longer. All these examples draw the same 24 edges. The study adds rules and ordered walks to the existing drawing. The blank results come from this atlas's searches. We make no priority claim about individual long words.

## The two blank counterexamples

In [v1.45.0](https://github.com/lcww1/turmite-highway-atlas/tree/v1.45.0/data/family-24/period-652), 347 selected histories all agreed on the inlet and exit totals. The full set of positive searches contains other routes. Two primitive 82-letter words, both at reference nine, take **99 trips instead of 97**. The two extra F entries are balanced by two extra E exits. The two earlier witnesses for these very same orders take 97 trips.

| Order | Split at the proof clock | F, G | First repeating path | Pose | Full read | Proof clock |
|---|---|---|---:|---:|---:|---:|
| [49](https://lcww1.github.io/turmite-highway-atlas/period652.html#pick-49) | (1, 0, 1) | 10, 8 | [31,541](data/family-24/period-732/Small82x31541/plate.png) | 31,542 | 31,543 | [31,725](data/family-24/period-732/Small82x31541.lean) |
| [104](https://lcww1.github.io/turmite-highway-atlas/period652.html#pick-104) | (2, 1, 0) | 10, 8 | [39,162](data/family-24/period-732/Small82x39162/plate.png) | 39,163 | 39,164 | [39,353](data/family-24/period-732/Small82x39162.lean) |

In the period-652 viewer, select the rule marked **F × 10** under “Rule length and path onset”. Advance the trip comparison to the end. The prescribed panel stops at 97. The right panel catches up on trip 99. Both tapes then agree at every protected cell. The proof clock comes 87 moves after the short target.

[Four additional rules](data/family-24/period-732/extras9.csv) · [Trip sequences and clocks](data/family-24/period-732/alternate.csv) · [Two phases per rule](data/family-24/period-732/extra_gates.csv) · [Source search rows](data/family-24/period-652/proposals.csv)

## What the interior forces

Put $m=n-2$. Work in the east-facing frame of the [short approach](PERIOD572.md). The earlier pose is $(2,-3)$ facing north. Use nonnegative $a\le m-3$, $b\le m-2$, $c<m$. Switch to the partner if $c=m$. Counts are unwrapped departures before the last arrival at H. A trip begins on entering the protected rays and ends on stepping outside them.

For the eight inlets and exits in the [original table](PERIOD652.md#what-can-be-constructed-for-arbitrary-length), with the usual heading parity, conservation fixes twelve totals. The remaining relations are $O_E-I_F=m$ and $O_D-I_G=2m+3$. Does the turn sequence force the other two numbers?

[Boundary.independent](data/family-24/period-732/Four.lean) answers this question for every admissible short target. For either choice of each bit $f,g$, Lean gives a legal preparation from an empty interior with

$$
I_F=m+1+2f,\qquad I_G=m+1+2g,\qquad
N_{\rm trips}=12n-11+2f+2g .
$$

| F | G | Trips at ten | Lean construction |
|---:|---:|---:|---|
| 9 | 9 | 109 | [00](data/family-24/period-732/Ports00.lean) |
| 11 | 9 | 111 | [10](data/family-24/period-732/Ports10.lean) |
| 9 | 11 | 111 | [01](data/family-24/period-732/Ports01.lean) |
| 11 | 11 | 113 | [11](data/family-24/period-732/Ports11.lean) |

The counts at the end agree as functions on the whole plane of protected counts. Each preparation uses $74n-80-4(a+b+c)$ interior moves. The schedules arose from a search at five followed by fitting affine repetition counts. Lean checks the formulas directly, including the individual steps, square circuits, alignment and final equality. No assumption about the completeness of the search is needed.

### Can another count occur?

At either inlet, let $v$ be the number of right turns taken while heading west. The only other possible heading there is east. The target count gives exactly two right turns. A southbound exit comes either from a westbound left or an eastbound right. Since each inlet cell has $m+1$ southbound exits, its westbound inlet count is $m-1+2v$. This leaves $m-1,m+1,m+3$.

At $Y=(-1,-4)$, immediately west of G, the southbound arrivals number $m+1$. Indeed the equal totals at F and Y and the $m+1$ southbound exits at F give this by subtraction. If $s$ right turns at Y are southbound, Y sends $m+3-2s$ moves east. G has $2(m+2)$ departures. Thus $I_G=m+1+2s$. Intersecting with the first list leaves **exactly** $m+1,m+3$ for G in the controlled problem. The case $I_F=m-1$ is unresolved. [Limits.lean](data/family-24/period-732/Limits.lean) checks the local arithmetic from the stated flow equations.

## Exterior returns

There is a short route from each of the eight exits to each of the eight inlets. [Bridges.checked](data/family-24/period-732/Bridges.lean) verifies all 64 paths in at most 24 moves each, without taking a single protected departure. Their union uses just 32 exterior departure cells.

To turn a schedule into an actual orbit, concatenate these paths, including the final return to H. Record each exterior cell's requested turns in chronological order. Append those strings in disjoint intervals after the $6n-3$ forced letters. Initialise each used exterior cell to its own interval's starting index. The initial head is at the first inlet. This leaves the protected tape empty. The walker reads each assigned string in order. Append one letter if necessary to avoid a proper power. All subsequent highway reads lie in the forced prefix.

The same construction can store several preparations in one word. Give each its own intervals and its own exterior seed. [Playback.lean](data/family-24/period-732/Playback.lean) proves that an interval supplies its required reads and that compatible cell histories give the actual walker steps. The Python compiler assembles the paths and assignments. The complete seeded construction is a mathematical argument with executable checks. The Lean lemmas cover the indicated components.

In the [five-letter example](data/family-24/period-732/example.json), one 999-letter word with four different exterior seeds realises $(0,0,1)$. All four begin at A. The respective full entrance clocks are 533, 581, 573 and 585 in code order 00, 01, 10, 11. The verifier also tests a single common word per reference length from five through ten, covering all four schedules for every short split. These seeds do not establish blank reachability.

### A sufficient test on four exterior cells

For F and G respectively, inspect the predecessor $P$ and its eastern neighbour $J$.

| Inlet | P | J |
|---|---|---|
| F | (0, −5) | (1, −5) |
| G | (1, −4) | (2, −4) |

Suppose P has $2m+1$ departures, at least $m+1$ southbound arrivals, and the heading axis at P is vertical. Suppose J has at most $m$ visits including the endpoint. For a compatible blank word P can turn right only once. At least $m$ of its southbound visits therefore send the walker east to J. J can accept at most $m$, so the remaining $m+1$ moves go west. This is [Collar.forced](data/family-24/period-732/Collar.lean), proved for the actual blank orbit in any orientation. These westward crossings count the inlet entries when the initial head is outside the inlet and the endpoint is H.

For an excess of two entries, [Collar.excess](data/family-24/period-732/Limits.lean) shows that P must have **at least $2m+3$ departures** under the same alignment and southbound lower bound. Even $2m+2$ departures allow only one right turn. At ten the first place to look for an exceptional G is therefore a run with at least 19 departures at $(1,-4)$.

The [selected-history table](data/family-24/period-732/collar.csv) verifies the ordinary exterior profile across 512 examples. A separate [census](data/family-24/period-732/census.py) uses a [C++ blank replay](data/family-24/period-732/outer.cpp) on 15,843 distinct entrance records from the positive search tables for periods 492, 572, 652 and 732, including supplementary phases where available. Deduplication uses the reference, literal word, clock, phase index and physical pose. Five records depart from the usual exterior signature. Four are at reference nine and one is at ten. None changes G.

| Order | F predecessor | Eastern neighbour | F entries | G entries |
|---:|---:|---:|---:|---:|
| Ordinary at nine | 15 | 7 | 8 | 8 |
| 49 | 18 | 16 | 10 | 8 |
| [54](https://lcww1.github.io/turmite-highway-atlas/period652.html#pick-54) | 15 | 18 | 8 | 8 |
| [66](https://lcww1.github.io/turmite-highway-atlas/period652.html#pick-66) | 15 | 17 | 8 | 8 |
| 104 | 18 | 15 | 10 | 8 |

At ten, [a second rule for order 42](https://lcww1.github.io/turmite-highway-atlas/period732.html#extra42) gives 21 departures at the eastern neighbour instead of eight. Both inlet counts stay at nine. Its path begins at [33,721](data/family-24/period-732/Small88x33721/plate.png) and its [Lean proof](data/family-24/period-732/Small88x33721.lean) enters at 34,557.

Orders 54 and 66 show that the four-cell test is sufficient without being necessary. In the [two excess cases](data/family-24/period-732/anomalies.csv), the predecessor of F has ten northbound arrivals and eight southbound arrivals. One right turn in each direction leaves ten westward departures.

## Reference ten

There are $6\cdot7\cdot9=378$ ordered phases. Pairing $(a,b,c)$ with $(5-a,6-b,8-c)$ gives 189 distinct cyclic orders of least period 732. Use the smaller of $63a+9b+c$ and $377-(63a+9b+c)$ for the order number. The two blocks move the head by $(2,2)$ in the local frame.

**The first search proved 165 orders from blank.** Every one has a primitive 88-letter witness, and every length from 174 works for all 165. The [per-order bounds](data/family-24/period-732/bounds.csv) can be smaller. A counting lower bound for a common length covering all 189 orders is 65. After 57 forced letters, seven extra letters offer only 128 possibilities. Each word selects at most one cyclic order.

[Fixed witnesses and exact onsets](data/family-24/period-732/fixed10.csv) · [All phases of the final approaches](data/family-24/period-732/gates.csv) · [Blank trip histories](data/family-24/period-732/visits.csv) · [Build a rule](https://lcww1.github.io/turmite-highway-atlas/realisation.html#target-10-0-0-0)

Every selected blank record uses 109 trips. 58 use precisely the original inlet sequence and 162 preserve its full pairing totals. The plate and trace start at full-read onset. The path, pose and full-read clocks are independent computational measurements. Each individual Lean proof certifies the blank entrance at its proof clock, the ordered highway, least period and primitivity. The separate prefix proof permits all sufficiently long lengths. The [kernel log](data/family-24/period-732/kernel.txt) covers 344 modules in this study.

### Search coverage

The [plans](data/family-24/period-732/plans.csv) cover 943,718,400 distinct suffix indices. An odd multiplier permutes the 31 free bits. The CPU and Metal pilot tested the same 4,194,304 indices to 114,000 moves and agreed on 55 positive words. Subsequent blocks used disjoint intervals and exclusive deadlines of 44,000 or 52,500 moves. The [filter receipts](data/family-24/period-732/filters.csv) include the grid and count limits. All marked indices return to the CPU for exact matching. The [screen ledger](data/family-24/period-732/screen.csv) and [positive records](data/family-24/period-732/proposals.csv) retain the pilot overlap. There are 5,552 distinct positive words. A negative screen is a finite observation.

**24 blank starts were open in v1.46.0.** The missing order numbers are 12, 23, 32, 39, 40, 59, 77, 84, 86, 94, 95, 104, 111, 112, 113, 121, 129, 140, 156, 167, 175, 176, 184, 185.

| Smaller of $c$ and $8-c$ | Proved | Open |
|---:|---:|---:|
| 0 | 42 | 0 |
| 1 | 42 | 0 |
| 2 | 42 | 0 |
| 3 | 24 | 18 |
| 4 | 15 | 6 |

The [subsequent search](CENTRAL732.md) covered the missing central values of $c$, tried longer clocks on fresh words and variants of earlier successes, and tracked the exterior predecessor of G in all positive histories. A proof of a general return mechanism from a completely blank lattice remains open.

## Reproduction

Set `atlas` to the absolute path of this release. Use Python 3.10 or later with assertions enabled, C11 and C++17. The first command checks the data, reconstructs generated Lean sources, replays the new boundary schedules, repeats the independent simulations and checks the measured onset windows. Omit `--blank` for the shorter audit.

```sh
set -eu
base="$atlas/data/family-24"
lib="$base/realisation"
seven="$base/period-492"
eight="$base/period-572"
nine="$base/period-652"
src="$base/period-732"
python3 -B "$atlas/tools/verify_period732.py" --blank
python3 -B "$lib/target.py" 10 0 0 0 --length 88
python3 -B "$src/returns.py" 5 0 0 1
```

The last command prints one shared word and the four seeds. Each seed is a list of triples giving the coordinates and the initial symbol. The heading codes 0, 1, 2 and 3 mean north, east, south and west.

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
cp "$src/proof492.py" "$src/recheck.py" .
for mod in Peel Rays Door OneGate Stencil Mass
do
    cp "$eight/$mod.lean" .
done
for mod in Boundary Load Match Inventory Supply Lock Conservation
do
    cp "$nine/$mod.lean" .
done
lp="$(lake env printenv LEAN_PATH):$PWD"
compiler="$(lake env which lean)"
for mod in Readout Diversity Itinerary ClockBound Peel Rays Door OneGate Stencil Mass Boundary Load Match Inventory Supply Lock Conservation
do
    LEAN_PATH="$lp" "$compiler" -s 262144 "$mod.lean" -o "$mod.olean" >"$mod.log" 2>&1
done
python3 -B proof492.py "$src" 4 fixed10.csv extras9.csv bounds.csv
for mod in Ports00 Ports01 Ports10 Ports11 Four Collar Limits Bridges Playback
do
    cp "$src/$mod.lean" .
    LEAN_PATH="$lp" "$compiler" -s 262144 "$mod.lean" -o "$mod.olean" >"$mod.log" 2>&1
done
while read -r mod
do
    cmp "$mod.lean" "$src/$mod.lean"
done <"$src/modules.txt"
python3 -B recheck.py "$src/modules.txt" 4
```

### Optional discovery campaigns

Reproducing the large searches is separate from checking the certificates. Use fresh scratch space on a Mac with Metal and the command-line compiler. The supplied filter was run on an Apple M5 Pro. The full screens take substantially longer than verification.

```sh
python3 -B "$src/replicate.py" raw 8
python3 -B "$atlas/tools/verify_period732.py" --raw raw
```

The replay checks candidate records, input batch hashes, exit counts, and the ordered GPU marks. The full raw blank checks and all Lean proofs are CPU-only. The validated Golly bridge supports literal words of one to eight letters. The rules being certified here contain 82 or 88 letters, so Golly was outside its validated range.
