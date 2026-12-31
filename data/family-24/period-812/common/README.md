# Period 812 at every length from 174

31 December 2026 · [Open problems](../../../../OPEN_PROBLEMS.md) · [Period 812](../../../../PERIOD812.md)

**The minimum common length in OP-03 is between 72 and 174 inclusive.** Every length from 174 works. At 173 we have 279 orders, including 206. Order 226 is the only gap in that search. We have no exclusion at 173.

Download the blank-start rules at [174](words174.csv), [178](words178.csv) or [182](words182.csv) letters, or the [partial list at 173](words173.csv).

## Order 206 at 178 letters

Two independently found primitive rules reach the same cyclic order in opposite starting phases. Each travels by (2,2) in least period 812. At both entrances the head points east. The peak measures the greatest number of departures at any one cell before entry.

| First split | Position | Entry after moves | Peak | Lean |
|---|---|---:|---:|---|
| (4,3,3) | (9,22) | 82,125 | 202 | [First rule](Short178x206.lean) |
| (2,4,6) | (20,5) | 90,347 | 207 | [Second rule](Short178x206Alt.lean) |

Take the first 159 letters of the [old prefix for 206](../lengths.csv) and append `LRLLLRRLRLRLRLLRRLR` for the first rule. For the other take the first 158 letters for **176** and append `RRLRLLLLRLLRRLLRRRRR`. Either split has label 206 after identifying the complementary phase. The first construction continues a search that previously stopped at a 160-letter prefix. The second borrows an approach from another order. The peak exceeds the word length, so changing the word length can change the approach. Each length was checked separately.

The [new table](shorter.csv) records complete words, actual splits, poses and clocks. At 178 both 206 rows are checked. The first is selected by the lookup tool. The seven other replacements at 178 retain their earlier [encodings](replacements.csv). All eight replacements at that length have Lean proofs. The other 272 orders keep their original entrance histories.

## Following the gap down to 173

The number of changed entrances at lengths 174 through 181 is respectively **10, 9, 8, 9, 8, 8, 8, 8**. Order 206 at 174 uses the first 158 letters of the old prefix for 226 followed by `LLLRLRRRRLRLLRLR`. It enters at (10,23) facing east after 101,539 moves. The phase and location need to travel with the rule.

[Lean kernel replay](short-kernel.txt) covers 17 individual proofs. These are the seven older alternatives at 178 plus the following ten approaches to order 206.

| Length | Entry after moves | Lean |
|---:|---:|---|
| 173 | 80,331 | [Proof](Short173x206.lean) |
| 174 | 101,539 | [Proof](Short174x206.lean) |
| 175 | 73,827 | [Proof](Short175x206.lean) |
| 176 | 99,275 | [Proof](Short176x206.lean) |
| 177 | 81,159 | [Proof](Short177x206.lean) |
| 178 | 82,125 and 90,347 | [First](Short178x206.lean) · [Second](Short178x206Alt.lean) |
| 179 | 99,819 | [Proof](Short179x206.lean) |
| 180 | 72,209 | [Proof](Short180x206.lean) |
| 181 | 105,655 | [Proof](Short181x206.lean) |

## Earlier bound of 182

The older 192-letter result preserves one particular approach per order. Allowing the rule to wrap and the walk to enter at another time removes that restriction. At length 182 the seven changes are as follows. All seven enter with the same phase, location and heading as their original records.

| Order | Letters kept | Added letters | Entry after moves | Peak | Lean |
|---:|---:|---|---:|---:|---|
| 86 | 182 | none | 51,723 | 184 | [Proof](Short182x086.lean) |
| 176 | 167 | LRRRLLLRRLLRLLR | 63,243 | 208 | [Proof](Short182x176.lean) |
| 186 | 171 | LLLRRRRLLRL | 80,301 | 218 | [Proof](Short182x186.lean) |
| 206 | 181 | R | 60,861 | 191 | [Proof](Short182x206.lean) |
| 216 | 180 | LR | 78,423 | 194 | [Proof](Short182x216.lean) |
| 226 | 182 | none | 59,651 | 193 | [Proof](Short182x226.lean) |
| 227 | 182 | none | 38,719 | 189 | [Proof](Short182x227.lean) |

Read each [replacement](replacements.csv) as the first `keep` letters of the [old cyclic prefix](../lengths.csv) followed by `suffix`. A blank suffix means truncate. The search tried truncations, then varied later letters, branching when an index was first read. An earlier search at the original pose for order 206 tested prefixes of 160 letters at length 178 and 162 letters at length 181. It stopped after 1.1 and 1.3 billion simulated moves respectively, without a hit. Neither search exhausted the alternatives. A branch could be dropped at the chosen pose if a protected cell exceeded its required unwrapped count. This pruning depends on the chosen pose. A search at a different pose can give a different answer.

For the other orders, preserve the whole approach. At or below the peak, take the requested initial letters and check that cycling them gives the entire prefix. Above the peak, append Ls and change the last L to R if needed for primitivity. The number of replacements at lengths 182 through 191 is respectively **7, 6, 5, 5, 4, 3, 3, 2, 2, 2**. These 39 records cover the gap to [the uniform Lean theorem from 192](../All812.lean). The remaining 14 rows cover seven changes at each of 178 and 181.

The lower bound is unchanged. Compatible primitive words of length at most 71 have at most eight free letters after the 63 prescribed turns, so at any one length there are at most 256 choices for 280 distinct orders. A fixed shorter length gives at most one choice when all its letters are forced.

## Checks and reproduction

From the repository root, use Python 3.10 or newer.

```sh
C=data/family-24/period-812/common
python3 -B "$C/verify.py"
python3 -B "$C/rays.py"
python3 -B "$C/counts.py"
python3 -B data/family-24/realisation/target.py 11 2 4 6 --length 178
```

* [The first checker](verify.py) replays all 280 original paths and the alternatives from blank with unwrapped departure counts. It checks the full protected region against the required history, validates primitivity and checks the exported CSV files. The CSV headings 0–3 denote north, east, south, west. An entrance clock is sufficient. It need not be the earliest.
* [The second checker](rays.py) runs all 5,320 spellings directly with colours modulo their lengths and a separate coordinate implementation. It constructs the requested turn blocks, verifies the 812 turns and ending pose, and compares the two grids on every forward translate of each read site. If the shift is d and a site is q, the final colour at q+d must equal the initial colour at q. Beyond the largest projection on d in either finite grid, both colours vanish. The comparison propagates by induction since one period only updates the sites read and the domain is closed under adding d. A smaller eventual position lag would give a smaller cyclic turn period, excluded by the turn-word check.
* [The seven generated proofs](prove.py) use the unwrapped replay, transfer it to the shorter cyclic rule, prove its length and primitivity, and identify its traversal and least period. [Kernel replay](kernel.txt) covers those seven replacements. The same generator with `--short` produces [17 further proofs](short-kernel.txt). The combined coverage at 174–191 is computational. The joint Lean theorem starts at 192.

To reproduce both sets of modules in an empty scratch directory, set `ATLAS` to this checkout and `CORE` to the prepared `inputs/core/.lake/build/lib/lean` directory from the [pinned length-54 kit](https://github.com/lcww1/turmite-lean/tree/3bf9ef8bdfcd66e7cd3446fa6fec647aed75f240/studies/op02-campaign). Use Lean 4.34.1 and one worker.

```sh
set -eu
export LEAN_NUM_THREADS=1 ELAN_TOOLCHAIN=leanprover/lean4:v4.34.1
b="$ATLAS/data/family-24"
c="$b/period-812/common"
mkdir TurmiteLean
cp -R "$CORE/TurmiteLean/." TurmiteLean/
cp "$b/Orders.lean" "$b/Geometry.lean" "$b/multiplicity/Multiplicity.lean" TurmiteLean/
export LEAN_PATH="$PWD"
for m in Orders Geometry Multiplicity CarrierMachine CarrierParts CarrierSound CarrierLift CarrierJoin FreeTurn Reachability Balance Completion
do
    if [ -f "$b/realisation/$m.lean" ]; then cp "$b/realisation/$m.lean" TurmiteLean/; fi
    lean -j1 -s 131072 "TurmiteLean/$m.lean" -o "TurmiteLean/$m.olean"
done
cp "$b/period-492/Diversity.lean" "$b/period-812/CheckPrefix.lean" .
lean -j1 -s 131072 Diversity.lean -o Diversity.olean
lean -j1 -s 131072 CheckPrefix.lean -o CheckPrefix.olean
python3 -B "$c/prove.py" >kernel.txt
python3 -B "$c/prove.py" --short >short-kernel.txt
cmp short-kernel.txt "$c/short-kernel.txt"
cmp kernel.txt "$c/kernel.txt"
for f in Short*x*.lean; do cmp "$f" "$c/$f"; done
```

## OP-07 under additional approach hypotheses

[Approach.lean](Approach.lean) checks two counting implications in Lean. They require more than the [original V conditions](../../../../PERIOD812.md#northbound-supply). Use the same short frame and stop before the 111-move approach. Count the last departure to H. Assume an exterior start off the cells concerned, the stated heading axes and the flow totals below. Through departure 63 the only right turns at each cell are numbered 10, 21, 32, 43 and 54, starting at one.

**At K.** Assume [the eastern conditions](../../../../CENTRAL732.md#what-a-change-at-g-would-require). All arrivals at K are horizontal, exactly nine moves go north to H and the last does so. Write g for west departures from V to G and N for north arrivals at V. East arrivals at K number N + 10 − g. A right facing east removes a north output and a right facing west adds one. Thus the difference between east-facing and west-facing rights is N + 1 − g. If the last departure is a right, at least one right must face west. Counting forced rights gives the following necessary ranges.

| (N, g) | Possible K departure counts after this test |
|---|---|
| (12, 10) or (14, 12) | 33–42 or at least 54 |
| (12, 12) | 11–20, 32–42 or at least 54 |

In particular, if K has at most 31 departures, an excess requires a change at G. This statement would be unsafe without the extra K conditions.

**At J and U.** Also consider the separate case of at most 31 departures and at most ten east arrivals at horizontal J. Require J to send N moves north. At vertical U = (0, −5) assume ten south arrivals, all east departures supplying J and a west count f in {8, 10, 12} as in the [inlet calculation](../../../../PERIOD732.md#can-another-count-occur). An excess requires N = 12, ten east arrivals and two west-facing rights at J, with no east-facing right. Hence J has 21–31 departures. At U the ten east departures balance the ten south arrivals, forcing equal right counts by heading. Among 18, 20 and 22 total departures only 22 uses an even number of rights. Thus f = 12 and U has one right of each heading.

[Replaying the 118 alternative spellings](counts.py) gives nine north arrivals every time. Each has ten entries at both F and G, and nine visits to each of J and K. These spellings may overlap earlier histories and are not added to the 1,179,071-record census.

To replay the arithmetic independently, copy Approach.lean to an empty directory and run `lean -o Approach.olean Approach.lean` followed by `LEAN_PATH=. leanchecker --verbose Approach` with Lean 4.34.1.
