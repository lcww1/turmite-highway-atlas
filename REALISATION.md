# Choosing a traversal from blank

[Period 1,292](PERIOD1292.md) completes reference seventeen. All 2,912 phases occur at every rule length from 461. Twelve suffixes work through nineteen. A separate family at sixteen has seven arbitrary final letters.

[Period 1,212](PERIOD1212.md) completes reference sixteen. All 2,340 phases occur at every rule length from 399. A 249-letter written suffix works at all seven references from twelve to eighteen.

[Period 1,132](PERIOD1132.md) completes reference fifteen. All 1,848 phases occur at every rule length from 387. Three earlier suffixes extend through seventeen.

[Period 1,052](PERIOD1052.md) completes reference fourteen and compares both extensions to reference sixteen. The combined proof covers all 1,430 phases at every rule length from 335.

[Period 972](PERIOD972.md) completes reference thirteen and extends the shared suffix to reference fifteen.

[Period 892](PERIOD892.md) completes reference twelve and gives one shared suffix for three reference lengths.

[Period 812 in v1.48.0](PERIOD812.md) adds all 280 orders at reference eleven, the second free-read clocks and a [restriction on northbound supply](PERIOD812.md#northbound-supply).

**v1.47.0** · [All 189 period-732 orders are now proved from blank](CENTRAL732.md), with a common sufficient length of 173. [Complete index](data/family-24/central-732/orders.csv) · [Length table](data/family-24/central-732/lengths.csv)

**Update in v1.46.0** — [Period 732](PERIOD732.md) extends the rule builder to 165 orders at reference ten. All 189 have finite exterior seeds. A single word can serve several different seeds.

**Update in v1.45.0** — [The new study](PERIOD652.md) gives every period-572 order at 72 letters, all 120 period-652 orders at 82 letters and an explicit preparation inside the protected region.

**Update in v1.44.0** — [The period-572 study](PERIOD572.md) gives all 70 orders at eight, all period-412 orders at 53 letters and a general formula for the last approach.

**Update in v1.43.0** — [The period-492 study](PERIOD492.md) supplies all 36 orders at seven, improves the common lengths at five and six to 43 and 54, and proves a turn-by-turn criterion for a blank approach. The original results follow.

[Interactive construction and plates](https://lcww1.github.io/turmite-highway-atlas/realisation.html) · [Proof sources](data/family-24/realisation/) · [Previous five determinations](MULTIPLICITY.md) · [Sources](SOURCES.md#prescribed-traversal-orders)

**Every order in this family that occurs from blank occurs at every sufficiently large primitive rule length.** The word can be constructed directly once a suitable finite history is known. Whether every seeded order has such a history remains open.

Here the family consists of two blocks with 29 right turns each on the [24-edge drawing](FAMILY24.md). Its reference word is $L^{n-2}RL$ for $n\ge5$. A *carrier* is a fixed L/R word that produces this particular ordered walk from blank. The carrier length can differ from $n$. The first block has counts $d=(a,b,c)$ and the other has $\bar d=(n-5-a,n-4-b,n-2-c)$. All six counts must be nonnegative. Swapping the two blocks changes the phase. One block takes $28(n-2)+8(a+b+c)+66$ moves. The two together have least period $80n-68$ and move by $(2,2)$ in a frame facing east.

## 1. The five blank-start proofs

The five [v1.40.0 rules and onset measurements](data/family-24/multiplicity/rules.csv) now have unconditional Lean proofs from blank. The proof links use the literal right positions, counting from zero. In particular the 389-letter rule turns right at 63, 128, 193, 258, 323 and 388. It repeats a 2,782-move block followed by a 2,350-move block, moving by $(-2,2)$ in the physical frame.

| Letters · proof | $n$ | First split | Path onset | Proved from | Least period | Physical shift |
|---|---:|---|---:|---:|---:|---|
| [389](data/family-24/realisation/Carrier389.lean) | 65 | (55, 3, 61) | 111,280,336 | 111,296,800 | 5,132 | (−2, 2) |
| [860](data/family-24/realisation/Carrier860.lean) | 143 | (1, 136, 0) | 223,132,984 | 223,171,069 | 11,372 | (−2, −2) |
| [861](data/family-24/realisation/Carrier861.lean) | 143 | (1, 0, 0) | 8,629,231,770 | 8,629,270,401 | 11,372 | (−2, −2) |
| [863](data/family-24/realisation/Carrier863.lean) | 143 | (138, 1, 0) | 6,633,944,195 | 6,633,983,398 | 11,372 | (2, −2) |
| [1,644](data/family-24/realisation/Carrier1644.lean) | 283 | (0, 1, 3) | 40,076,643,769 | 40,076,718,226 | 22,572 | (2, −2) |

Times count completed physical moves. The path, pose and full-read onsets are separate computational measurements. Lean starts from blank and proves the aligned entrance at the displayed witness clock, three periods after the recorded first matching block boundary. It proves the exact ordered turns and least period from that point onwards. It makes no minimality claim for the entrance clock.

### What the kernel checks

1. [CarrierMachine](data/family-24/realisation/CarrierMachine.lean) packs the wait to the next right turn at each literal colour. Identical four-left circuits can be taken together. [CarrierSound](data/family-24/realisation/CarrierSound.lean) proves agreement with individual moves, including the clock and the final left turns.
2. [CarrierParts](data/family-24/realisation/CarrierParts.lean) checks up to 16,384 rights at a time, grouped into [517 segments](data/family-24/realisation/segments.csv) totalling 16,443 checks and 269,349,294 rights. C++ supplies candidate states for parallel replay. [CarrierJoin](data/family-24/realisation/CarrierJoin.lean) requires the entire grid, pose and clock to agree at each join, from the literal blank. Hashes help reproduce the inputs. The proof uses the states themselves.
3. [CarrierLift](data/family-24/realisation/CarrierLift.lean) checks the head, the protected tape in a finite strip and a bound for the untouched tail. On this region a single unwrapped count describes the carrier and the seeded reference after reduction modulo their respective lengths. The [multiplicity bound](MULTIPLICITY.md) keeps all future reads within the common prefix. The proved path equality transfers the turn sequence and leastness.

Each case has theorems `entered`, `traversal` and `least`. The accompanying text files print their axiom dependencies. The [supporting audit](data/family-24/realisation/audit.txt) and [kernel replay](data/family-24/realisation/kernel.txt) cover the general results. The proofs use only the standard Lean dependencies `propext`, `Classical.choice` and `Quot.sound`.

## 2. Which splits are reachable?

[Reachability.finite_criterion](data/family-24/realisation/Reachability.lean) gives an equivalence for every split and every fixed word. Use a translation and rotation to align the head with the origin facing east. The theorem uses the reference handedness. Reflecting a walk exchanges L and R.

A word realises the ordered walk from blank **if and only if** both conditions hold.

1. The first $K=6n-3$ letters of its infinite cyclic spelling agree with the same prefix of the repeated reference word.
2. At some finite clock the head is aligned and the **actual numbers of earlier departures**, before any reduction modulo the word length, match the required history on the thirteen protected forward rays.

To get the history, take each pre-move position in one period, counting repetitions. Translate it back by $(2,2)$ repeatedly, adding one to each translated cell still in the protected region. This counts what earlier copies of the period would have deposited. The [builder](https://lcww1.github.io/turmite-highway-atlas/realisation.html#make-order) displays the result. A finite check suffices because the required counts vanish for $x\ge5$ and a finite prelude has a last occupied column.

For sufficiency the counts give the congruences used in the propagation proof. For necessity, move the aligned frame forward by whole periods until the protected region has passed all cells touched in the transient. Only earlier copies of the cycle contribute there. Thus the exact history is eventually attained even if an earlier witness only passed the congruence test. The equivalence gives no uniform deadline for finding a witness.

### When can two compatible rules first disagree?

The first possible departure outside the forced prefix occurs when a cell has already been used $K$ times. The [affine checker](data/family-24/realisation/FreeTurn.lean) and [first-read proof](data/family-24/realisation/FirstLetter.lean) locate it for every compatible word, starting north from blank. Short cyclic words may already fix this next letter by wraparound.

| Reference length | Completed moves | Cell | Heading before the turn |
|---|---:|---|---|
| 5 | 1,034 | (−1, −3) | South |
| 6 | 2,112 | (−4, 0) | South |
| All $n\ge7$ | $268n-231$ | (−1, −2) | East |

The last row is a proof for $n=7+k$ with arbitrary natural $k$. Square counts and turn guards are checked as affine expressions. At lengths 5 through 8, Golly 5.0, production TurmiteCore and literal simulation agreed at [all eight endpoints](data/family-24/realisation/endpoints.json), just before and after this turn. The comparison checks the head and nonzero tape. It measures neither visited history nor the long carriers.

### The next test case has period 412

At $n=6$ the 30 possible first splits form 15 orders up to exchange. We found [ten fixed words](data/family-24/realisation/six.csv) covering **six orders**. Each has its own Lean proof from blank, exact onset window, trace and plate. These are additional determinations on a known drawing. The six orders are absent from the [earlier 132 walks](data/family-24/walks.csv). We make no claim of worldwide priority.

| Representative | Other block | Witness lengths | Earliest observed path onset | All lengths from · proof |
|---|---|---|---:|---:|
| (0, 0, 3) | (1, 2, 1) | 49, 50, 50 | 94,017 | [129](data/family-24/realisation/Order6x129.lean) |
| (0, 0, 4) | (1, 2, 0) | 46, 49, 50 | 101,215 | [116](data/family-24/realisation/Order6x116.lean) |
| (0, 1, 0) | (1, 1, 4) | 49 | 158,489 | [138](data/family-24/realisation/Order6x138.lean) |
| (0, 1, 2) | (1, 1, 2) | 48 | 481,032 | [210](data/family-24/realisation/Order6x210.lean) |
| (0, 1, 4) | (1, 1, 0) | 50 | 16,552 | [73](data/family-24/realisation/Order6x73.lean) |
| (0, 2, 1) | (1, 0, 3) | 50 | 595,944 | [227](data/family-24/realisation/Order6x227.lean) |

We [screened](data/family-24/realisation/screen.csv) all 262,143 primitive words of lengths 7 through 50 satisfying the forced 33-letter opening in this orientation. For each word we tested the 1,000,000 aligned starting clocks from 0 through 999,999, allowing a further 411 turns to finish the last window. The [shortlist](data/family-24/realisation/matches.csv) contains 3,286 words matching at least 64 turns. Twelve reached 412. The two temporary matches diverged after [576](data/family-24/realisation/miss-LLLLRLLLLLRLLLLLRLLLLLRLLLLLRLLLLRLLRRLRLRRRRLRLL.csv) and [2,276](data/family-24/realisation/miss-LLLLRLLLLLRLLLLLRLLLLLRLLLLLRLLLLRRRLLLLRLLRLLRRLL.csv) turns. The latter lasted more than five periods. A repeated turn pattern can still encounter the wrong history ahead.

**Update in v1.42.0** — [All nine remaining orders now have Lean proofs from blank](PERIOD412.md). The original finite screen makes no exclusion for later clocks, longer words or general reachability.

## 3. Constructing an order at a prescribed length

Take any compatible word with a raw entrance at time $T$. Let $B$ be the larger of $K$ and the largest number of departures from any single cell in the first $T$ moves. The following rule gives a primitive word of **every length $M>B$**. It also works at $M=B$ if the retained prefix is already primitive.

1. Take the first $B$ letters of the cyclic source.
2. Fill the remaining $M-B$ positions with L.
3. If this gives a proper power, change the last added letter to R.

The first $B$ letters preserve every read in the prelude. The new word therefore reaches exactly the same raw history and inherits the infinite traversal. [Reachability.lean](data/family-24/realisation/Reachability.lean) proves the history transfer and an initial $2B$ bound using an all-L tail. [Completion.lean](data/family-24/realisation/Completion.lean) gives the stronger bound above.

**Why one letter suffices.** Suppose both completions were powers with periods $p,q\le M/2$. Write $i=M-1$ for the last index. If $p=q$, both last letters equal the common letter at $i-p$. Otherwise $p+q\le i$. Use the shared prefix to step from $i-p$ back by $q$ and from $i-q$ back by $p$. Both paths reach $i-p-q$. The last letters must therefore agree, a contradiction.

### Proving a prefix length from the final grid

[Balance.lean](data/family-24/realisation/Balance.lean) sums the final colours inside a finite rectangle after clipping each to $B$. Each unit comes from a physical move. If any cell anywhere received more than $B$ departures, at least one move would be missing from that sum. Wrapping a colour or failing to include an occupied cell can only reduce it. Thus equality with the clock $T$ proves the bound at every cell. With a test word longer than $B$ there was no wrap and the certified residues give the full earlier history.

The [prefix table](data/family-24/realisation/prefixes.csv) gives 41 computationally checked histories covering 18 orders. The maxima come from [unwrapped replay](data/family-24/realisation/usage.cpp). The ten chosen prefixes for the four orders at five and six orders at six also have Lean proofs of the bounds, primitivity at the boundary and existence at every greater length. For the larger orders, the specific numerical bounds rely on computational measurements. Their blank proofs and the general extension theorem are independent of those measurements. None of these sufficient lengths is claimed to be optimal.

### Selecting all four orders at five

| $n=5$ first block | Block lengths | All lengths from · proof | Example length | Path onset |
|---|---|---:|---|---:|
| (0, 1, 0) | 158 + 174 | [172](data/family-24/realisation/Order5x172.lean) | 348 | 367,482 |
| (0, 1, 1) | 166 + 166 | [174](data/family-24/realisation/Order5x174.lean) | 348 | 449,700 |
| (0, 1, 2) | 174 + 158 | [112](data/family-24/realisation/Order5x112.lean) | 348 | 65,557 |
| (0, 1, 3) | 182 + 150 | [57](data/family-24/realisation/Order5x57.lean) | 114 and 348 | 11,786 |

[AllFour.every_order](data/family-24/realisation/AllFour.lean) proves that **every period-332 order is available at every length from 174 onwards**, up to the choice of first block. The [five example designs](data/family-24/realisation/designs.csv) have separate direct proofs from blank. The four at length 348 illustrate the original all-L padding bound. The two equal-sized blocks of the second order still have different traversals.

The [command-line builder](data/family-24/realisation/target.py) can also search without a cached history. It branches only when a previously unused visit index is requested, trying L and R. Unwrapped indices are consecutive because each departure increments one count by one. At any finite horizon the tree is finite and includes the prefix of every compatible trajectory through that time. A successful history can be extended to a primitive word immediately. Increasing the horizon eventually finds any realisable order, but the search can grow exponentially and can run indefinitely for a missing order.

## Verification record

We repeated the build in a fresh copy of the pinned source. The 389-letter case, the ten period-412 certificates, the five fixed designs, the ten length guarantees and the combined four-order proof reproduced their source and axiom reports byte for byte. We then ran [a separate kernel replay](data/family-24/realisation/rechecked.txt) on the four 389-letter segments, their join, all ten length proofs and the combined theorem. All five large proofs used the kernel during compilation. The separate replay covers the listed subset. C and C++ replays of all five large blank starts matched the earlier trace and onset files.

## Reproduction

Use Python 3.10 or later with assertions enabled. Set `atlas` to the absolute path of this edition. Run in a fresh scratch copy of [TurmiteLean at 56b2de76](https://github.com/lcww1/turmite-lean/tree/56b2de7639d43bfc49d7fc929bc225a9afd0a76f) with Lean 4.34.1. Keep the scratch copy separate from any existing builds. The complete replay can take hours. Allow at least 50 GiB free and reduce the number of concurrent workers to suit memory. The segment driver requires 30 GiB of remaining space.

```sh
set -eu
base="$atlas/data/family-24"
src="$base/realisation"
cp "$base/Orders.lean" "$base/Geometry.lean" "$base/multiplicity/Multiplicity.lean" TurmiteLean/
for mod in CarrierMachine CarrierParts CarrierSound CarrierLift CarrierJoin FreeTurn FirstLetter Reachability Balance Completion
do
    cp "$src/$mod.lean" TurmiteLean/
done
cp "$src/parts.py" "$src/join.py" "$src/small.py" "$src/compact.py" "$src/AllFour.lean" "$src/AuditCarrier.lean" .
lake build TurmiteLean.CarrierJoin TurmiteLean.FirstLetter TurmiteLean.Completion
lake env lean AuditCarrier.lean
lake env leanchecker --verbose $(cut -d' ' -f2 "$src/kernel.txt")
c++ -std=c++17 -O3 "$src/emit.cpp" -o emit
python3 -B parts.py "$base/multiplicity" 6
python3 -B join.py "$base/multiplicity"
for n in 389 860 861 863 1644
do
    cmp "Carrier$n.lean" "$src/Carrier$n.lean"
done
python3 -B small.py "$src" six.csv designs.csv
python3 -B compact.py "$src"
LEAN_PATH="$(lake env printenv LEAN_PATH):$PWD" "$(lake env which lean)" AllFour.lean
python3 -B "$atlas/tools/verify_realisation.py" --blank --proposals "$PWD/proposals"
```

For the 389-letter case alone, append `389` to both the `parts.py` and `join.py` commands and compare just `Carrier389.lean`. The full proposal check requires all five. The default Python verifier audits the published files without rebuilding Lean.

To repeat the separate replay after the build above, run these commands from the scratch project.

```sh
(
    export LEAN_NUM_THREADS=2
    lp="$(lake env printenv LEAN_PATH):$PWD"
    leanbin="$(lake env which lean)"
    checker="$(lake env which leanchecker)"
    export LEAN_PATH="$lp"
    "$leanbin" AllFour.lean -o AllFour.olean
    "$leanbin" -s 131072 Carrier389.lean -o Carrier389.olean
    "$checker" --verbose $(cut -d' ' -f2 "$src/rechecked.txt")
)
```

The following optional checks reproduce the screen, numerical bounds and a sample design. The screen and prefix measurements are substantial simulations.

```sh
c++ -std=c++17 -O3 "$src/six.cpp" -o six
python3 -B "$src/six.py" ./six raw 1000000 50 2
python3 -B "$atlas/tools/verify_realisation.py" --screen raw
python3 -B "$atlas/tools/verify_multiplicity.py" --blank
c++ -std=c++17 -O3 "$src/usage.cpp" -o usage
python3 -B "$src/prefix_table.py" ./usage
python3 -B "$src/target.py" 5 0 1 3 --length 348 --output order.txt
python3 -B "$src/target.py" 6 0 0 0 --search 2112
```

For the optional eight endpoint checks, [independent.py](data/family-24/realisation/independent.py) accepts a scratch copy of the Turmite Golly bridge with its pinned CPU build and Golly 5.0, followed by a fresh output directory. It can generate missing rule files in that copy. The bridge is a separate local dependency. The ordinary verifier independently reconstructs the published state hashes.
