# All 280 period-812 orders from blank

[Period 892](PERIOD892.md) completes reference twelve and gives one shared suffix for three reference lengths.

[Explore the grid](https://lcww1.github.io/turmite-highway-atlas/period812.html) · [Build a rule](https://lcww1.github.io/turmite-highway-atlas/realisation.html#target-11-2-4-6) · [All orders](data/family-24/period-812/orders.csv) · [Reproduce the results](#reproduction)

**At 165 letters, [279 orders have witnesses](data/family-24/period-812/common/partial165.csv). Only order 226 remains.**

**All 280 orders have primitive blank-start rules at every length from 166.** [Download the 166-letter words](data/family-24/period-812/common/words166.csv). Two [independent replay checks](data/family-24/period-812/common/README.md) cover lengths 166–191. The [joint Lean theorem](data/family-24/period-812/All812.lean) covers both starting phases from 192. This completes 714 orders for reference lengths five through eleven. The drawing is the same set of 24 edges. The new results concern blank reachability and traversal order. We make no priority claim for the individual long words.

At reference length eleven, the first block has $0\le a\le6$, $0\le b\le7$ and $0\le c\le9$. The next block uses $(6-a,7-b,9-c)$. The order ID is the smaller of $80a+10b+c$ and its complement to 559. These 560 phases give 280 pairs. The two blocks translate the head by $(2,2)$ in the local frame and have combined least period 812. The reference length describes the family. The actual blank-start rules can be much longer.

[![Period-812 order 206](data/family-24/period-812/Order206/plate.png)](https://lcww1.github.io/turmite-highway-atlas/period812.html#pick-206)

[Order 206](https://lcww1.github.io/turmite-highway-atlas/period812.html#pick-206) closed the last gap in the search. Its proof enters on the partner phase $(4,3,3)$, followed by $(2,4,6)$. This is a useful example of the difference between the onset clocks and a later clock chosen for the proof.

| Order | Letters | Path | Pose | Full read | Lean entrance |
|---|---:|---:|---:|---:|---:|
| [170](data/family-24/period-812/Order170/plate.png) | 92 | 11,326 | 11,327 | 11,711 | [11,911](data/family-24/period-812/Order170.lean) |
| [186](data/family-24/period-812/Order186/plate.png) | 192 | 53,984 | 53,985 | 54,325 | [54,573](data/family-24/period-812/Order186.lean) |
| [206](data/family-24/period-812/Order206/plate.png) | 189 | 61,360 | 61,361 | 61,718 | [61,965](data/family-24/period-812/Order206.lean) |
| [216](data/family-24/period-812/Order216/plate.png) | 192 | 73,705 | 73,706 | 74,124 | [74,347](data/family-24/period-812/Order216.lean) |

The first three clocks mark the earliest repeating positions, positions with headings, and positions with headings and readings. Independent forward and reverse programs check the preceding mismatches and repeating windows. The plates begin at full-read onset. Each Lean module checks a blank replay with unwrapped counts, transfers it to the published word by cyclic letter agreement and proves primitivity, ordered traversal and least period at the listed entrance. The earlier onset clocks are computational measurements.

[Primary records](data/family-24/period-812/fixed11.csv) · [Both phases](data/family-24/period-812/gates.csv) · [Original search words](data/family-24/period-812/sources.csv) · [All 282 plates and proofs](https://lcww1.github.io/turmite-highway-atlas/period812.html#files812)

## Which lengths work?

The selected primary words range from 90 through 192 letters. To preserve a specified approach, take $B$ to be the larger of 63 and the largest unwrapped departure count before the proof clock. The [prefix theorem](CENTRAL732.md#which-lengths-reproduce-a-given-approach) shows that agreement on this cyclic prefix is necessary and sufficient for a compatible rule to follow exactly that turn history.

For a proposed length $L\le B$, repeat the first $L$ letters. They must reproduce all $B$ letters, and the shorter word must be primitive. For longer lengths, one last letter suffices to prevent a proper power. [The exact length table](data/family-24/period-812/lengths.csv) lists the shorter possibilities and the start of the continuous range for each selected history. Orders 186 and 216 set the common bound of 192. No smaller length works for all **these histories**. Changing the approach lowers the common upper bound to **166**. At that length 260 original histories work and 20 use new entrances. At [167 letters](data/family-24/period-812/common/words167.csv), 19 change. At [168 letters](data/family-24/period-812/common/words168.csv), 18 change. At [169 letters](data/family-24/period-812/common/words169.csv), 17 change, including orders 96, 206, 226 and 227. [All changed approaches at 166, 167, 168, 169, 170 and 173](data/family-24/period-812/common/README.md) have Lean proofs. Counting gives a lower bound of 72 for a common length, since 63 letters are fixed and eight more bits provide only 256 choices.

For every $k\ge0$ the [payload theorem](data/family-24/period-812/All812.lean) gives at least $2^k$ primitive rules of length $193+k$ per order. The free letters occupy a prescribed block, followed by one final letter. The [explorer](https://lcww1.github.io/turmite-highway-atlas/period812.html#carry812) lets you specify them.

## How the orders were found

The first screen permuted 31 suffix bits behind the forced 63-letter prefix. Its fifteen disjoint 94-letter batches covered 125,829,120 inputs with an exclusive deadline of 82,000 moves. A CPU control on the first 2,097,152 inputs independently found the same 21 positive records as Metal followed by CPU replay.

Subsequent searches used late changes to successful cyclic spellings. Each trial keeps the letters up to a selected rank, flips one letter and enumerates or samples the suffix. Every trajectory starts with a blank grid. For focused batches, the mask suppresses already covered orders unless an exterior count at the tested short phase is unusual. It also suppresses masked long-phase returns. The retained set is a targeted sample.

| Cumulative coverage in the [ledger](data/family-24/period-812/runs.csv) | Orders |
|---|---:|
| All 94-letter Metal batches | 156 |
| First four groups of variants | 218 |
| After `third` and `lift` | 268 |
| After `deep` and `near` | 276 |
| After `delta` | 280 |

Including later attempts to shorten prefixes and to vary the exterior, the searches ran 157,467,319 trials excluding the overlapping control and retained 3,814,766 positive records. Different suffixes can describe exactly the same path. These totals include such repeats and cannot estimate the prevalence of highways among unrestricted words.

## Northbound supply

[Inspect the counts](https://lcww1.github.io/turmite-highway-atlas/period812.html#supply) · [Earlier approach conditions](CENTRAL732.md#what-a-change-at-g-would-require) · [Exterior census](data/family-24/period-812/supply.csv)

Can a blank orbit send more than the usual number of northbound moves into the predecessor of G? **No example emerged.** The following restriction holds for any reference $n\ge5$ under the stated approach conditions.

Put $m=n-2$. Use the short phase, switching to the partner when $c=m$. In the local frame, G is $(0,-4)$, its predecessor V is $(1,-4)$, and J is $(1,-5)$ directly below V. Stop at the final arrival at H, before the short approach. At eleven that approach takes 111 moves.

Assume a compatible blank word, vertical headings at V, exactly $m+1$ arrivals facing south at V, and either $m+1$ or $m+3$ westward departures from V. Let $N$ count arrivals facing north. This includes the initial heading if the orbit starts at V. For an exterior start off these cells, northbound arrivals come from J and westward departures are the entries at G.

[NorthSupply.supply](data/family-24/period-812/NorthSupply.lean) gives just four possibilities.

| $N$ | West to G | Right turns facing south | Right turns facing north |
|---:|---:|---:|---:|
| $m$ | $m+1$ | 1 | 0 |
| $m+3$ | $m+1$ | 0 | 2 |
| $m+3$ | $m+3$ | 1 | 1 |
| $m+5$ | $m+3$ | 0 | 2 |

There is no assumed visit cap at V. Before the third right turn, $3m+4$ departures would already include at least $2m+3$ facing north. At most two of those can turn right, leaving at least $2m+1>m+3$ westward moves. This contradicts the westward bound. With only the first two right turns available, westward output is $N$ plus the southbound rights minus the northbound rights. The forced ranks of those rights give the table.

At eleven, an excess therefore raises $N$ from nine to **12 or 14**. G could still have ten entries in one of the 12-arrival cases. We must inspect N directly.

The [upstream theorem](data/family-24/period-812/Junction.lean) additionally assumes horizontal arrivals at J and that J's northward output equals N. With at most $m$ eastbound arrivals at J, an excess requires at least $3m+5$ departures there, or 32 at eleven. With at most $m+1$ eastbound arrivals and at most $3m+4$ departures, an excess requires exactly $m+1$ eastbound arrivals, two westbound rights and no eastbound right. In this case $N=m+3$.

[Two additional arithmetic tests](data/family-24/period-812/common/README.md) apply at eleven under explicit neighbouring flow assumptions. In particular, with the eastern conditions and no initial arrival at K, the hidden case of twelve north arrivals and ten entries at G requires at least 33 departures from K. The same is true of fourteen north arrivals. [Lean proof](data/family-24/period-812/common/Approach.lean)

### Two instructive blank orbits

| Order | Letters | F entries | J visits | North from J | G entries | Proof clock |
|---|---:|---:|---:|---:|---:|---:|
| [179](https://lcww1.github.io/turmite-highway-atlas/period812.html#pick-179) | 94 | 12 | 19 | 9 | 10 | [63,873](data/family-24/period-812/Supply179.lean) |
| [208](https://lcww1.github.io/turmite-highway-atlas/period812.html#pick-208) | 198 | 10 | 28 | 9 | 10 | [30,336](data/family-24/period-812/Supply208.lean) |

At 179, J receives ten eastbound arrivals. One turns right and the others supply nine northbound moves. At 208 there are nine eastbound arrivals and nineteen westbound ones. One right turn in each direction cancels the change. [Compare the two extra rules](data/family-24/period-812/extras.csv) and their [trip clocks](data/family-24/period-812/extras_visits.csv).

Across 1,179,071 distinct approach records, 7,970 had twelve F entries. All had nine northbound arrivals at V and ten G entries. The key for deduplication uses the full-entry clock, phase index, physical pose and entire cyclic prefix read through the short target. A separate final search of 4,243,456 variants around seven unusual approaches is included in these totals. J reached at most 28 visits. These finite observations leave both the northbound excess and the change at G open.

## When a new letter can matter

[Interactive clocks](https://lcww1.github.io/turmite-highway-atlas/period812.html#clocks) · [Affine checker](data/family-24/period-812/NextFree.lean) · [Clock proofs](data/family-24/period-812/SecondRead.lean)

Index the infinite cyclic spelling from zero. The family fixes $K=6n-3$ letters. A cell uses index $j$ after $j$ earlier departures from that cell. A new read means the first use anywhere of a previously unrequested index. For a short word this may be another use of the same physical letter.

For every $n\ge7$ the first free read, at rank $K$, occurs at $268n-231$ at $(-1,-2)$ facing east. The **second** free read, at rank $K+1$, occurs at the same cell. Its clock and heading depend on the first choice.

| First free letter | Second clock from blank | Heading | Extra moves after first read |
|---|---:|---|---:|
| L | $372n-279$ | west | $104n-48$ |
| R | $288n-235$ | east | $20n-4$ |

At eleven the clocks are 2,717, then 3,813 for L or 2,933 for R. The R branch also reads index 63 at a different cell immediately before it first reads index 64. The checker allows repeated use of that first choice. Square circuits are checked as affine repetitions in $n-7$. Simulation suggested the formulas. Lean proves the clocks, poses and absence of earlier reads for the full range.

### A constructive search for any reference

[SearchTree.lean](data/family-24/period-812/SearchTree.lean) gives a finite list for any deadline. Keep a known cyclic prefix. Simulate until the next unread rank or the deadline. Only the former requires two branches. Every new rank is exactly the next index, since one cell has already used all the lower ranks. Each child agrees with the parent through that prefix and chooses a different next turn.

The list contains no repeated turn histories. If any compatible word reaches a given unwrapped entrance by the deadline, one member reaches it at the very same clock and in the same frame. A member can be a proper power. The [completion theorem](data/family-24/realisation/Completion.lean) gives primitive extensions of a successful prefix. [TwoBranches.lean](data/family-24/period-812/TwoBranches.lean) applies the separate clocks to bound the remaining search depth after each first choice.

As a check, the [executable tree](data/family-24/period-812/tree812.py) was compared with every 12-bit extension at each reference from five through sixteen, stopping 48 moves after the first free read. The 4,096 candidate spellings per reference give just two distinct histories. The verifier also follows the tree to each of the 282 published entrances. [Comparison table](data/family-24/period-812/tree.csv)

This is a complete search **through a chosen deadline**. A deadline guaranteed to succeed for every admissible split at arbitrary $n$ remains unknown. The clock formulas alone do not prove universal blank reachability.

## Reproduction

Set `atlas` to the absolute path of this release. Use Python 3.10 or later with assertions enabled and C11 and C++17 compilers. The default check validates the tables and traces and regenerates the certificate sources. The full check adds independent blank replays, the decision-tree comparison and the sparse target detector. The literal words here exceed the validated one-to-eight-letter range of the Golly bridge.

```sh
set -eu
add="$atlas/data/family-24/period-812"
python3 -B "$atlas/tools/verify_period812.py" --blank
python3 -B "$atlas/data/family-24/realisation/target.py" 11 2 4 6 --length 192
python3 -B "$add/tree812.py" 11 2934
```

The last command lists one spelling and the endpoint for each of three turn histories. Larger deadlines may require exponentially more work.

### Lean

Use a fresh scratch checkout of [TurmiteLean at 56b2de76](https://github.com/lcww1/turmite-lean/tree/56b2de7639d43bfc49d7fc929bc225a9afd0a76f) with Lean 4.34.1. Run [the build script](data/family-24/period-812/build.sh) from its root. It copies prerequisites into that checkout, regenerates the main proofs, compares all module sources and runs kernel replay. The argument sets the worker count.

```sh
sh "$add/build.sh" 4
```

[290 modules](data/family-24/period-812/modules.txt) · [Kernel replay log](data/family-24/period-812/kernel.txt) · [Per-order generator](data/family-24/period-812/proof812.py)

### Optional discovery replay

The discovery screens need substantial additional time and disk space on macOS with Metal. Start in a fresh scratch directory. [Input tables](data/family-24/period-812/inputs) specify the parent rules, the rank intervals to flip and any order masks. The [ledger](data/family-24/period-812/runs.csv) records search parameters, batch hashes and hashes of the ordered results. The optional replay checks those receipts, source hits and the exterior census. Verification of the positive certificates requires no GPU.

```sh
python3 -B "$add/replicate812.py" campaign 8
python3 -B "$atlas/tools/verify_period812.py" --raw campaign/work
```
