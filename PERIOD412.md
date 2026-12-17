# All fifteen period-412 orders from blank

**Update in v1.44.0** — [The period-572 study](PERIOD572.md) gives all 70 orders at eight, all period-412 orders at 53 letters and a general formula for the last approach.

**Update in v1.43.0** — [The period-492 study](PERIOD492.md) supplies all 36 orders at seven, improves the common lengths at five and six to 43 and 54, and proves a turn-by-turn criterion for a blank approach. The original results follow.

[Compare the walks](https://lcww1.github.io/turmite-highway-atlas/period412.html) · [Build a rule](https://lcww1.github.io/turmite-highway-atlas/realisation.html#target-6-0-0-2) · [Combined Lean theorem](data/family-24/period-412/AllFifteen.lean) · [All 116 records](data/family-24/period-412/witnesses.csv) · [Sources](SOURCES.md#completing-the-period-412-orders)

**Every one of the 15 orders in the 29-right family at reference length six occurs from blank with a primitive 55-letter word. Every order also occurs at every primitive rule length from 108 onwards.** Lean proves both statements. The same fixed word runs throughout each experiment.

The reference length describes the seeded family. It does not specify the length of the blank-start word. Each block has 29 right turns. The two blocks have counts $(a,b,c)$ and $(1-a,2-b,4-c)$. They translate the walker by $(2,2)$ together in the east-facing frame. There are $2\cdot3\cdot5=30$ possible initial blocks. Exchanging the blocks changes phase, leaving 15 orders by the [order classification](data/family-24/Orders.lean).

The [previous edition](https://github.com/lcww1/turmite-highway-atlas/blob/v1.41.0/REALISATION.md) had six of these orders from blank. The nine additions close this gap. The seeded family and the 24-edge drawing were already known. “New” below means new to this atlas from blank. The comparison makes no claim of worldwide priority.

## Fifteen witnesses at one length

Each row uses the earliest verified aligned entrance among the 55-letter words found for that order. The representative has $a=0$. The proof can enter at either block. Follow the path clock to the plate or the proof clock to the exact word and Lean theorems. [Fixed-length table](data/family-24/period-412/fixed.csv) · [Longer constructions](data/family-24/period-412/bounds.csv)

| Representative | Proof enters at | Status | Path onset | Proved from | All lengths from |
|---|---|---|---:|---:|---:|
| (0, 0, 0) | (1, 2, 4) | New | [14,254](data/family-24/period-412/Small55x14254/plate.png) | [14,550](data/family-24/period-412/Small55x14254.lean) | [64](data/family-24/period-412/Bound00.lean) |
| (0, 0, 1) | (0, 0, 1) | New | [28,211](data/family-24/period-412/Small55x28211/plate.png) | [28,322](data/family-24/period-412/Small55x28211.lean) | [89](data/family-24/period-412/Bound01.lean) |
| (0, 0, 2) | (0, 0, 2) | New | [32,686](data/family-24/period-412/Small55x32686/plate.png) | [33,007](data/family-24/period-412/Small55x32686.lean) | [82](data/family-24/period-412/Bound02.lean) |
| (0, 0, 3) | (1, 2, 1) | Earlier | [66,434](data/family-24/period-412/Small55x66434/plate.png) | [66,743](data/family-24/period-412/Small55x66434.lean) | [108](data/family-24/period-412/Bound03.lean) |
| (0, 0, 4) | (1, 2, 0) | Earlier | [199,381](data/family-24/period-412/Small55x199381/plate.png) | [199,723](data/family-24/period-412/Small55x199381.lean) | [102](data/family-24/period-412/Bound04.lean) |
| (0, 1, 0) | (0, 1, 0) | Earlier | [112,503](data/family-24/period-412/Small55x112503/plate.png) | [112,814](data/family-24/period-412/Small55x112503.lean) | [76](data/family-24/period-412/Bound05.lean) |
| (0, 1, 1) | (0, 1, 1) | New | [42,271](data/family-24/period-412/Small55x42271/plate.png) | [42,600](data/family-24/period-412/Small55x42271.lean) | [96](data/family-24/period-412/Bound06.lean) |
| (0, 1, 2) | (1, 1, 2) | Earlier | [31,014](data/family-24/period-412/Small55x31014/plate.png) | [31,117](data/family-24/period-412/Small55x31014.lean) | [86](data/family-24/period-412/Bound07.lean) |
| (0, 1, 3) | (0, 1, 3) | New | [47,636](data/family-24/period-412/Small55x47636/plate.png) | [47,989](data/family-24/period-412/Small55x47636.lean) | [101](data/family-24/period-412/Bound08.lean) |
| (0, 1, 4) | (0, 1, 4) | Earlier | [96,125](data/family-24/period-412/Small55x96125/plate.png) | [96,478](data/family-24/period-412/Small55x96125.lean) | [73](data/family-24/period-412/Bound09.lean) |
| (0, 2, 0) | (1, 0, 4) | New | [23,200](data/family-24/period-412/Small55x23200/plate.png) | [23,713](data/family-24/period-412/Small55x23200.lean) | [60](data/family-24/period-412/Bound10.lean) |
| (0, 2, 1) | (1, 0, 3) | Earlier | [165,216](data/family-24/period-412/Small55x165216/plate.png) | [165,595](data/family-24/period-412/Small55x165216.lean) | [91](data/family-24/period-412/Bound11.lean) |
| (0, 2, 2) | (0, 2, 2) | New | [15,782](data/family-24/period-412/Small55x15782/plate.png) | [16,095](data/family-24/period-412/Small55x15782.lean) | [64](data/family-24/period-412/Bound12.lean) |
| (0, 2, 3) | (0, 2, 3) | New | [34,321](data/family-24/period-412/Small55x34321/plate.png) | [34,624](data/family-24/period-412/Small55x34321.lean) | [81](data/family-24/period-412/Bound13.lean) |
| (0, 2, 4) | (1, 0, 0) | New | [26,511](data/family-24/period-412/Small55x26511/plate.png) | [26,828](data/family-24/period-412/Small55x26511.lean) | [77](data/family-24/period-412/Bound14.lean) |

Path onset is the first time from which positions repeat with the displacement. The pose onset also requires equal headings and the full-read onset includes the colour before the turn. These three computational measurements are checked by literal replay and an onset window that includes the previous failing step. Lean proves the approach from blank, exact ordered turns, perpetual translation, primitivity of the rule and least period from the later entrance clock. The entrance time counts completed physical moves.

The last outstanding order in the search was $(0,0,2)$ paired with $(1,2,2)$. The blocks take 194 and 218 moves. An [early discovery](data/family-24/period-412/Small55x60708.lean) reached the entrance at 61,003 moves. Another [55-letter word](data/family-24/period-412/Small55x32686.lean) reached it at 33,007 moves, with path onset 32,686. Both are in the archive.

## How three cells identify a split

Write $g(x,y)$ for the number of **earlier departures** from a cell, before reduction modulo the word length. At an aligned raw entrance the walker is at the origin facing east. The new [Readout.decode theorem](data/family-24/period-412/Readout.lean) holds for every reference length $n\ge5$ in this family.

| Cell | Earlier departures | At six |
|---|---:|---:|
| $(0,0)$ | $n-2$ | 4 |
| $(-3,-4)$ | $5n-1$ | 29 |
| $(-4,-3)$ | $4n-6-a$ | $18-a$ |
| $(-2,-5)$ | $4n-5-b$ | $19-b$ |
| $(3,-3)$ | $n-2-c$ | $4-c$ |

The first two checks quickly reject most clocks. The last three recover the ordered split directly. For example, the counts 18, 19 and 2 give $(0,0,2)$. They identify which history to test. They cannot by themselves certify a highway.

To derive these equations, subtract the departures still to come at each site from its [total multiplicity](MULTIPLICITY.md). The proof counts fixed turns and variable four-left circuits separately in the two blocks. At each of the three distinguishing cells only one adjustable count survives.

The [finite-history criterion](data/family-24/realisation/Reachability.lean) requires the first 33 cyclic letters of the repeated reference word and an aligned history matching every protected cell. For each of the 30 phases we computed this target by translating earlier copies of the period back by multiples of $(2,2)$. A dense scanner tests all thirteen forward rays, including zero counts. A separate sparse implementation checks every positive and reruns any trajectory that approached the dense boundary. The first raw entrance need not be the earliest onset of the eventual path.

## What the search covered

| Word length | Primitive words | Starting clocks per word | Sparse boundary reruns | Verified rules |
|---:|---:|---:|---:|---:|
| 51 | 262,144 | 200,000 | 205 | 3 |
| 52 | 524,288 | 200,000 | 384 | 6 |
| 53 | 1,048,576 | 200,000 | 900 | 13 |
| 54 | 2,097,151 | 200,000 | 1,653 | 19 |
| 55 | 4,194,304 | 400,000 | 17,620 | 75 |
| **Total** | **8,126,463** | | **20,762** | **116** |

We enumerated the suffixes after the forced 33-letter opening in the reference handedness. The one imprimitive length-54 word was omitted. Clocks begin at zero and exclude the upper bound. Each word contributes at most its first successful raw entrance. Boundary reruns yielded no additional successes. All 116 positive records passed the separate sparse test, an independent count replay and two literal trace and onset checks. The [screen manifest](data/family-24/period-412/screen.csv) records input hashes. The [hit table](data/family-24/period-412/hits.csv) records the clock, phase index, position and heading.

Of the 116 new words, 74 realise the nine new orders and 42 realise previously recorded orders. Each rule has a plate, period trace, onset window, proof and axiom report. The 116 are supplemental examples for this drawing. They leave the main catalogue totals unchanged.

## Proofs and length guarantees

[AllFifteen.every_order](data/family-24/period-412/AllFifteen.lean) quantifies over every valid initial split at six. Its conclusion allows either phase of that order and requires a primitive word of the requested length, an aligned infinite walk from blank and a highway of least period 412. The proof handles $M=55$ and $M\ge108$.

For each order the second construction retains a prefix of length $B$ long enough to preserve every turn before the entrance. The [balance test](data/family-24/realisation/Balance.lean) bounds all prior reads by summing clipped tape values. The prefix itself is primitive in all 15 selected cases. For a longer length we append lefts, changing the last added letter to R if needed by the [completion theorem](data/family-24/realisation/Completion.lean). The largest selected $B$ is 108. One order uses a 73-letter prefix from the previous edition. The other fourteen use the new search.

A second kernel replay passed for [all 133 new modules](data/family-24/period-412/kernel.txt), comprising 116 fixed words, 15 bounds, the general readout and the combined theorem. The dependencies reported by Lean are drawn only from `propext`, `Classical.choice` and `Quot.sound`. Native Golly's validated bridge is limited to words of at most eight letters, so it was not used on these 51–55-letter rules.

**Open questions.** The results do not establish the shortest common length or the least threshold for all larger lengths. A missed word may enter later. Realisability of every split at larger reference lengths remains open.

## Reproduction

Use a fresh scratch checkout of [TurmiteLean at 56b2de76](https://github.com/lcww1/turmite-lean/tree/56b2de7639d43bfc49d7fc929bc225a9afd0a76f) with Lean 4.34.1, C11, C++17 and Python 3.10 or later. Set `atlas` to the absolute path of the atlas checkout. Keep assertions enabled. The jobs below use the scratch directory for outputs. Adjust worker counts for available memory.

```sh
set -eu
base="$atlas/data/family-24"
lib="$base/realisation"
src="$base/period-412"
cp "$base/Orders.lean" "$base/Geometry.lean" "$base/multiplicity/Multiplicity.lean" TurmiteLean/
for mod in CarrierMachine CarrierParts CarrierSound CarrierLift CarrierJoin FreeTurn FirstLetter Reachability Balance Completion
do
    cp "$lib/$mod.lean" TurmiteLean/
done
lake build TurmiteLean.CarrierJoin TurmiteLean.Completion
cp "$lib/parts.py" "$lib/small.py" "$lib/compact.py" .
cp "$src/proofs.py" "$src/choose412.py" "$src/combined.py" "$src/recheck.py" .
cp "$src/Readout.lean" .
lake env lean Readout.lean -o Readout.olean >Readout.log
python3 -B proofs.py "$src" 4
python3 -B combined.py "$src"
cmp AllFifteen.lean "$src/AllFifteen.lean"
LEAN_PATH="$(lake env printenv LEAN_PATH):$PWD" "$(lake env which lean)" -s 262144 AllFifteen.lean -o AllFifteen.olean >AllFifteen.log
python3 -B recheck.py "$src" 4
python3 -B "$atlas/tools/verify_period412.py" --blank
```

The default Python verifier checks the archive, generated proof inputs, traversal identities and onset windows. The `--blank` option additionally runs the C and C++ replays from blank. The following separate computation reproduces the discovery screen and boundary checks. The scanner uses a finite working rectangle and aborts on counter overflow. The sparse checker starts each boundary case again from blank.

```sh
mkdir raw
c++ -O3 -std=c++17 "$src/hunt.cpp" -o hunt
c++ -O3 -std=c++17 "$src/edge.cpp" -o edge
python3 -B "$src/scan.py" ./hunt "$src/targets.txt" raw/short 200000 8 51 52
python3 -B "$src/scan.py" ./hunt "$src/targets.txt" raw/middle 200000 8 53 54
python3 -B "$src/scan.py" ./hunt "$src/targets.txt" raw/common 400000 8 55 55
python3 -B "$src/census.py" ./hunt ./edge regenerated.txt raw
cmp regenerated.txt "$src/targets.txt"
python3 -B "$atlas/tools/verify_period412.py" --raw raw
```

For a direct example, the first command below prints a 55-letter witness for $(0,0,2)$. The second generates a 108-letter rule by specifying the other phase. Both requests specify the same order up to block exchange.

```sh
python3 -B "$lib/target.py" 6 0 0 2 --length 55
python3 -B "$lib/target.py" 6 1 2 2 --length 108
```
