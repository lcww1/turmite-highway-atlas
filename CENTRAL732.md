# All 189 period-732 orders from blank

[Period 812 in v1.48.0](PERIOD812.md) adds all 280 orders at reference eleven, the second free-read clocks and a [restriction on northbound supply](PERIOD812.md#northbound-supply).

[Explore the completed grid](https://lcww1.github.io/turmite-highway-atlas/period732.html) · [Build a rule](https://lcww1.github.io/turmite-highway-atlas/realisation.html#target-10-2-5-5) · [Full order index](data/family-24/central-732/orders.csv) · [Reproduction](#reproduction)

**For every one of the 189 orders and every integer length $M\ge173$, a primitive $M$-letter rule reaches that order from the blank lattice.** The [combined Lean theorem](data/family-24/central-732/Direct10.lean) covers all 378 choices of starting phase. The 24 new blank proofs close the last gaps at reference ten. This brings the total for reference lengths five through ten to 434 cyclic orders.

The reference length describes the highway family. The actual rule may be much longer. At ten, the admissible triples have $0\le a\le5$, $0\le b\le6$, $0\le c\le8$. A second block uses $(5-a,6-b,8-c)$. The order number is the smaller of $j=63a+9b+c$ and $377-j$. Each order has least period 732 and displacement $(2,2)$ in its local frame. They all visit the same 24 edges. This release adds blank-start determinations to an existing drawing. We make no claim of priority for the individual long words.

## The last 24 orders

[Order 176](https://lcww1.github.io/turmite-highway-atlas/period732.html#pick-176) has blocks of 386 and 346 moves. Start with the 88-letter source for order 5 in the [last four search inputs](data/family-24/central-732/last.csv). The eventual winner shares the first 114 letters of its cyclic spelling. At move 19,374 the head faces north at $(3,-7)$. It reads index 114 for the first time. The old rule turns left. The new rule turns right. Changing subsequent choices leads to the missing order. Its 178-letter search word can be shortened to 140 letters while retaining all 142 letters read from the cyclic spelling.

[![Order 176, one period of the 140-letter rule](data/family-24/central-732/Small140x50019/plate.png)](https://lcww1.github.io/turmite-highway-atlas/period732.html#pick-176)

**The four clocks have different meanings.** Path is the first repeating position sequence, pose adds heading, and full adds the cell reading. They are computed by forward replay and backward extension, including the preceding mismatch. Each plate starts at full onset. Lean verifies the blank entrance at the proof clock, primitivity, the prescribed walk and the least period. The earlier onset times are computational results.

| Order | First split | Letters | Path | Pose | Full | Proof clock |
|---:|:---:|---:|---:|---:|---:|---:|
| [12](https://lcww1.github.io/turmite-highway-atlas/period732.html#pick-12) | (0, 1, 3) | 88 | [57,471](data/family-24/central-732/Small88x57471/plate.png) | 57,472 | 57,832 | [58,108](data/family-24/central-732/Small88x57471.lean) |
| [23](https://lcww1.github.io/turmite-highway-atlas/period732.html#pick-23) | (0, 2, 5) | 118 | [16,884](data/family-24/central-732/Small118x16884/plate.png) | 16,885 | 16,889 | [17,079](data/family-24/central-732/Small118x16884.lean) |
| [32](https://lcww1.github.io/turmite-highway-atlas/period732.html#pick-32) | (0, 3, 5) | 125 | [35,520](data/family-24/central-732/Small125x35520/plate.png) | 35,521 | 35,913 | [36,157](data/family-24/central-732/Small125x35520.lean) |
| [39](https://lcww1.github.io/turmite-highway-atlas/period732.html#pick-39) | (0, 4, 3) | 88 | [29,954](data/family-24/central-732/Small88x29954/plate.png) | 29,955 | 30,339 | [30,591](data/family-24/central-732/Small88x29954.lean) |
| [40](https://lcww1.github.io/turmite-highway-atlas/period732.html#pick-40) | (0, 4, 4) | 88 | [46,325](data/family-24/central-732/Small88x46325/plate.png) | 46,326 | 46,718 | [46,962](data/family-24/central-732/Small88x46325.lean) |
| [59](https://lcww1.github.io/turmite-highway-atlas/period732.html#pick-59) | (0, 6, 5) | 124 | [27,567](data/family-24/central-732/Small124x27567/plate.png) | 27,568 | 27,984 | [28,204](data/family-24/central-732/Small124x27567.lean) |
| [77](https://lcww1.github.io/turmite-highway-atlas/period732.html#pick-77) | (1, 1, 5) | 168 | [63,934](data/family-24/central-732/Small168x63934/plate.png) | 63,935 | 64,009 | [64,199](data/family-24/central-732/Small168x63934.lean) |
| [84](https://lcww1.github.io/turmite-highway-atlas/period732.html#pick-84) | (1, 2, 3) | 133 | [30,556](data/family-24/central-732/Small133x30556/plate.png) | 30,557 | 30,885 | [31,089](data/family-24/central-732/Small133x30556.lean) |
| [86](https://lcww1.github.io/turmite-highway-atlas/period732.html#pick-86) | (1, 2, 5) | 88 | [49,035](data/family-24/central-732/Small88x49035/plate.png) | 49,036 | 49,388 | [49,608](data/family-24/central-732/Small88x49035.lean) |
| [94](https://lcww1.github.io/turmite-highway-atlas/period732.html#pick-94) | (1, 3, 4) | 127 | [40,090](data/family-24/central-732/Small127x40090/plate.png) | 40,091 | 40,416 | [40,627](data/family-24/central-732/Small127x40090.lean) |
| [95](https://lcww1.github.io/turmite-highway-atlas/period732.html#pick-95) | (1, 3, 5) | 163 | [68,361](data/family-24/central-732/Small163x68361/plate.png) | 68,362 | 68,678 | [68,898](data/family-24/central-732/Small163x68361.lean) |
| [104](https://lcww1.github.io/turmite-highway-atlas/period732.html#pick-104) | (1, 4, 5) | 127 | [21,006](data/family-24/central-732/Small127x21006/plate.png) | 21,007 | 21,332 | [21,551](data/family-24/central-732/Small127x21006.lean) |
| [111](https://lcww1.github.io/turmite-highway-atlas/period732.html#pick-111) | (1, 5, 3) | 162 | [57,958](data/family-24/central-732/Small162x57958/plate.png) | 57,959 | 58,335 | [58,509](data/family-24/central-732/Small162x57958.lean) |
| [112](https://lcww1.github.io/turmite-highway-atlas/period732.html#pick-112) | (1, 5, 4) | 88 | [12,108](data/family-24/central-732/Small88x12108/plate.png) | 12,109 | 12,393 | [12,661](data/family-24/central-732/Small88x12108.lean) |
| [113](https://lcww1.github.io/turmite-highway-atlas/period732.html#pick-113) | (1, 5, 5) | 125 | [32,958](data/family-24/central-732/Small125x32958/plate.png) | 32,959 | 33,291 | [33,511](data/family-24/central-732/Small125x32958.lean) |
| [121](https://lcww1.github.io/turmite-highway-atlas/period732.html#pick-121) | (1, 6, 4) | 107 | [19,008](data/family-24/central-732/Small107x19008/plate.png) | 19,009 | 19,337 | [19,565](data/family-24/central-732/Small107x19008.lean) |
| [129](https://lcww1.github.io/turmite-highway-atlas/period732.html#pick-129) | (2, 0, 3) | 88 | [54,904](data/family-24/central-732/Small88x54904/plate.png) | 54,905 | 55,214 | [55,434](data/family-24/central-732/Small88x54904.lean) |
| [140](https://lcww1.github.io/turmite-highway-atlas/period732.html#pick-140) | (2, 1, 5) | 127 | [42,060](data/family-24/central-732/Small127x42060/plate.png) | 42,061 | 42,065 | [42,255](data/family-24/central-732/Small127x42060.lean) |
| [156](https://lcww1.github.io/turmite-highway-atlas/period732.html#pick-156) | (2, 3, 3) | 105 | [16,312](data/family-24/central-732/Small105x16312/plate.png) | 16,313 | 16,613 | [16,857](data/family-24/central-732/Small105x16312.lean) |
| [167](https://lcww1.github.io/turmite-highway-atlas/period732.html#pick-167) | (2, 4, 5) | 88 | [101,427](data/family-24/central-732/Small88x101427/plate.png) | 101,428 | 101,816 | [102,052](data/family-24/central-732/Small88x101427.lean) |
| [175](https://lcww1.github.io/turmite-highway-atlas/period732.html#pick-175) | (2, 5, 4) | 110 | [10,404](data/family-24/central-732/Small110x10404/plate.png) | 10,405 | 10,753 | [10,965](data/family-24/central-732/Small110x10404.lean) |
| [176](https://lcww1.github.io/turmite-highway-atlas/period732.html#pick-176) | (2, 5, 5) | 140 | [50,019](data/family-24/central-732/Small140x50019/plate.png) | 50,020 | 50,357 | [50,560](data/family-24/central-732/Small140x50019.lean) |
| [184](https://lcww1.github.io/turmite-highway-atlas/period732.html#pick-184) | (2, 6, 4) | 111 | [18,098](data/family-24/central-732/Small111x18098/plate.png) | 18,099 | 18,455 | [18,667](data/family-24/central-732/Small111x18098.lean) |
| [185](https://lcww1.github.io/turmite-highway-atlas/period732.html#pick-185) | (2, 6, 5) | 136 | [35,853](data/family-24/central-732/Small136x35853/plate.png) | 35,854 | 36,203 | [36,422](data/family-24/central-732/Small136x35853.lean) |

[New records](data/family-24/central-732/witnesses.csv) · [Source words before shortening](data/family-24/central-732/sources.csv) · [Both phases](data/family-24/central-732/gates.csv) · [All 189 selected words](data/family-24/central-732/fixed10.csv)

The seven new 88-letter examples bring the selected count at that length to 172. The remaining 17 examples use 105 to 168 letters. The question of whether all 189 orders can be attained at length 88 is open. Among the 24 new records, all use 109 protected trips, eight reproduce the prescribed inlet order and 23 reproduce its inlet-to-exit pairing totals. See the [observed trip clocks](data/family-24/central-732/visits.csv).

## How the search changed

Only $c=3,4,5$ remained. The first five groups used fresh, disjoint blocks of $2^{24}$ suffix indices at 88 letters, with an exclusive deadline of 116,000 moves. The sample begins at index 675,282,944. A CPU comparison on the first 4,194,304 indices independently found the same 48 positive records as the Metal screen followed by CPU replay. The other searches start with known approaches. They copy the cyclic spelling up to a late index, flip that letter and enumerate or sample the rest. The order-176 search used only four parents. A parent supplies letters, never a tape or a head position. Every trial starts from blank.

| Search | Input trials | Exclusive deadline | New orders selected from this search |
|---|---:|---:|---|
| Five 88-letter blocks | 83,886,080 | 116,000 | 12, 40, 86, 112, 129, 167 |
| 88-letter variants | 163,145 | 74,000 | 39 |
| 174-letter variants | 1,899,730 | 77,000 | 23, 94, 111, 121, 156, 184 |
| 133-letter variants | 2,439,407 | 92,000 | 32, 84, 175 |
| Central 174-letter variants | 2,210,814 | 97,000 | 59, 77, 95, 104, 113, 140, 185 |
| Last four parents, 178 letters | 2,359,296 | 103,000 | 176 |

The [ledger](data/family-24/central-732/search.csv) counts 92,958,472 trials excluding the overlapping control. Of 2,870,938 positive records, 387,590 have proof clocks of at least 44,000. Related suffixes often produce the very same history. These counts include repeated trials and give no estimate of the frequency among unrestricted words. The source table picks a matching run for each selected record. The longer horizons mattered, especially for order 167, whose 88-letter witness enters at 102,052.

## Which lengths reproduce a given approach?

Let $W$ be the maximum number of departures at any one cell before a clock $T$. Rank zero denotes the first departure at a cell. A history of width $W$ necessarily reads **every** index from zero to $W-1$, since a cell attaining the maximum has used each of them.

[Frontier.exact_prefix](data/family-24/central-732/Frontier.lean) proves, for arbitrary words, that equality of the first $T$ turns from blank is equivalent to equality of their first $W$ cyclic letters. The next unread index can only be $W$. The fork theorem identifies the first divergent turn when that index is changed. For a fixed oriented target, stopping on first entry gives a further property. After including the required family prefix, one first-entry spelling cannot strictly extend another. These results apply at any reference length. They give a way to discard redundant branches and measure how many independent choices are really being tested. They do not guarantee that every split is reached.

To preserve both this history and the family, keep the first $B=\max(W,6n-3)$ cyclic letters. Write this string as $s$. For $L\le B$ the only possible rule is its first $L$ letters. It works exactly when that word is primitive and its repetitions spell all of $s$. For $L>B$, freely choose the next $L-B-1$ letters. At least one final letter prevents a proper power by the [completion theorem](data/family-24/realisation/Completion.lean).

The [length table](data/family-24/central-732/lengths.csv) records the isolated shorter lengths and the start of the uninterrupted range for each of the 189 selected histories. **173 is the first common length for this particular set of histories.** The same cyclic orders could have other approaches. The counting lower bound on a common rule length remains 65, since 57 letters are forced and seven more bits distinguish at most 128 orders.

Order 75 is the limiting case. It reads 174 letters, but the 174th equals the first. Its 173-letter prefix is primitive. [The extra proof](data/family-24/central-732/Small173x49881.lean) certifies the same entrance at 50,402. The [prefix proofs](data/family-24/central-732/bounds.csv) handle every order from length 174. At length $175+k$, [Tails10.any_payload](data/family-24/central-732/Tails10.lean) supplies at least $2^k$ distinct primitive rules per order, with $k$ freely specified letters.

## What a change at G would require

[The earlier study](PERIOD732.md) establishes that both inlet counts can change under prescribed exterior returns and that F changes in some actual blank runs. **Does G ever change from blank?** The new evidence leaves this question open.

Put $m=n-2$. Use the short target in the local frame. Let $V=(1,-4)$ be the predecessor of G, $K=(2,-4)$ its eastern neighbour and $H=(2,-3)$ the last arrival. Assume the usual heading axes, exactly $m+1$ southbound arrivals at V, exactly $m$ northbound moves from K to H, and a last step from K north to H. Count departures up to that last step, inclusive. G is entered from V on a westward step. The westward flow counts the entries if the head did not begin in G.

If V sends $m+3$ steps west, [GateEast.lean](data/family-24/central-732/GateEast.lean) proves all the following for the actual compatible orbit.

1. V has at least $2m+4$ departures, hence at least $m+1$ eastward departures to K. The earlier lower bound was $2m+3$. Equality there would give $m$ eastward steps. That differs by one from the southbound arrival count, impossible after exactly two right turns.
2. K has at least $m+2$ departures. At least one of the **first $m$** visits is westbound, before the final step. Otherwise all $m$ initial left turns would send the walker north, leaving no room for the final northward move. The extra westbound visit is in addition to the $m+1$ eastbound arrivals.

At reference ten the thresholds are 20 departures at V and ten at K, with a westbound arrival among the first eight. The hypotheses are explicit. An arbitrary seeded preparation need not meet them.

| Blank screen | Distinct approach records | Largest V count | Largest K count | G entries |
|---|---:|---:|---:|---:|
| [Ten, central search](data/family-24/central-732/profiles.csv) | 635,367 | 17 | 8 | 9 |
| [Nine, four earlier exceptions](data/family-24/central-732/nearby_profiles.csv) | 75,276 | 15 | 22 | 8 |
| [Nine, order-104 follow-up](data/family-24/central-732/touch_profiles.csv) | 93,898 | 15 | 22 | 8 |

Each row deduplicates within one screen using the proof clock, phase index, physical pose and full cyclic prefix read before the short target. For $c=m$ the replay continues to the partner's short target. The rows can overlap. Counts are departures from blank, with no reduction modulo word length.

The first search at nine tried 1,179,655 suffix variants through a deadline of 96,000. Exactly one retained approach had 22 departures at K. [Order 104](https://lcww1.github.io/turmite-highway-atlas/period652.html#pick-104) uses a 138-letter word and reaches the full entrance at 54,997. Its first six visits to K are westbound. F receives ten entries, G receives eight. An additional 884,736 trials with deadline 125,000 produced several different counts at K. V remained at 15. The next useful test is to vary the northbound supply to V while preserving the short interior history. The obstruction at V persists even when K is heavily visited.

[All 22 visits](data/family-24/central-732/east_steps.csv) · [Plate](data/family-24/central-732/Small138x54889/plate.png) · [Lean certificate](data/family-24/central-732/Small138x54889.lean) · [Inlet clocks](data/family-24/central-732/east_visits.csv)

## Reproduction

Set `atlas` to the absolute path of this release. The two CPU checks use Python 3.10 or later with assertions enabled and C11 and C++17 compilers. The first checks the original 165-order snapshot. The second checks the additions, the joint table and the exact lengths. They include independent forward and backward simulations. The validated Golly bridge is limited to literal words of one to eight letters, outside the lengths in this study.

```sh
set -eu
python3 -B "$atlas/tools/verify_period732.py" --blank
python3 -B "$atlas/tools/verify_central732.py" --blank
python3 -B "$atlas/data/family-24/realisation/target.py" 10 2 5 5 --length 140
```

### Lean

First run the [v1.46.0 build instructions](PERIOD732.md#lean) in a fresh checkout at the specified TurmiteLean commit, keeping that working directory and its shell variables. This supplies the earlier certificates. The next commands regenerate the new individual and combined proofs and compare all 54 modules before kernel replay.

```sh
add="$base/central-732"
python3 -B proof492.py "$add" 4 witnesses.csv bounds.csv extra75.csv east9.csv
python3 -B "$add/combine10.py" "$add"
python3 -B "$add/free10.py" "$add"
cp "$add/GateEast.lean" "$add/Frontier.lean" .
for mod in GateEast Frontier Direct10 Tails10
do
    LEAN_PATH="$lp" "$compiler" -s 262144 "$mod.lean" -o "$mod.olean" >"$mod.log" 2>&1
done
while read -r mod
do
    cmp "$mod.lean" "$add/$mod.lean"
done <"$add/modules.txt"
python3 -B recheck.py "$add/modules.txt" 4
```

[Kernel replay log](data/family-24/central-732/kernel.txt) · [Module list](data/family-24/central-732/modules.txt)

### Optional search replay

The large discovery campaigns are separate from verification. Run on macOS with Metal in fresh scratch space. The supplied parent tables specify the cyclic spelling and the inclusive lower and exclusive upper index to flip. For each flip, the driver enumerates a short remainder or uses the recorded random seed to sample longer ones. It rejects proper powers. The original paired and sparse detectors are reused from the first release. This procedure compares batch hashes, GPU mark files, ordered positive records, selected source words and the exterior profiles. It needs substantial additional time and disk space.

```sh
python3 -B "$atlas/data/family-24/central-732/repeat.py" campaign 8
python3 -B "$atlas/tools/verify_central732.py" --raw campaign/work
```
