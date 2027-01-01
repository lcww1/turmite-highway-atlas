# Order 226 · Deletions and lower bounds on onset

[Common lengths](README.md) · [Previous all-pose test](angles226.md) · [Generator and checks](delete226.py)

**The common minimum remains between 72 and 166.** With a deadline there is a stronger bound. If all 280 orders must start their periodic turns by move 120,000, the common length is at least **82**. At length 165 the same deadline rules out every compatible subsequence of the five published order-226 rules at lengths 166–170.

These calculations start blank facing north. They allow arbitrary positions, headings and cyclic phases at onset. The clock counts completed physical moves, so a turn onset A means the departures numbered A, A+1, … follow the periodic schedule, starting with departure zero at the origin. Repeating positions from A imply repeating turns from A+1, since the heading at A+1 is determined by two successive positions. Subtract one for a lower bound on position-only onset.

## No common length below 82 with the stated deadline

Fewer than 72 letters cannot accommodate 280 orders with the fixed first 63 letters. For each length from 72 through 81 we tested **every** continuation of those letters for order 226. This includes proper powers. The [results](short226.txt) cover 523,776 inputs with no unresolved guard.

| Length | Inputs | Only deadline | Lag 564 | Other lag 812 |
|---:|---:|---:|---:|---:|
| 72 | 512 | 510 | 2 | 0 |
| 73 | 1,024 | 1,021 | 3 | 0 |
| 74 | 2,048 | 2,045 | 3 | 0 |
| 75 | 4,096 | 4,080 | 16 | 0 |
| 76 | 8,192 | 8,180 | 12 | 0 |
| 77 | 16,384 | 16,365 | 19 | 0 |
| 78 | 32,768 | 32,716 | 52 | 0 |
| 79 | 65,536 | 65,423 | 112 | 1 |
| 80 | 131,072 | 130,876 | 195 | 1 |
| 81 | 262,144 | 261,703 | 437 | 4 |
| **Total** | **523,776** | **522,919** | **851** | **6** |

The [necessary block argument](angles226.md) is unchanged. A fixed rotation of the target's primitive 812-turn schedule must start at most 811 moves after turn onset. Each search checks absence of this block in the first 121,623 moves or certifies that an incompatible translation has already taken over. Departure counts are reduced modulo the current rule length at every read. The [earlier checker](angles226.cpp) is reused with the accepted input lengths adjusted. The lag-564 and other lag-812 columns give exclusions for all time. The remaining cases leave later onsets open. OP-03 has no deadline.

## Every compatible deletion from the first five longer witnesses

From the [published order-226 words](shorter.csv) at lengths 166–170, delete letters anywhere to obtain length 165 while keeping the obligatory 63-letter prefix. Discard spellings already covered by the five 148-letter prefixes of the previous all-pose test and count each remaining spelling in its first source. The [new results](delete226.txt) are as follows.

| Source | Distinct deletions | New inputs | Only deadline | Lag 564 | Other lag 812 |
|---:|---:|---:|---:|---:|---:|
| 166 | 41 | 30 | 29 | 0 | 1 |
| 167 | 986 | 931 | 929 | 0 | 2 |
| 168 | 15,373 | 15,139 | 14,833 | 13 | 293 |
| 169 | 108,901 | 108,520 | 107,536 | 327 | 657 |
| 170 | 1,169,486 | 1,168,758 | 1,163,529 | 1,386 | 3,843 |
| **Total** | **1,294,787** | **1,293,378** | **1,286,856** | **1,726** | **4,796** |

All these deletions are primitive. Only periods 11, 33 and 55 among the proper divisors of 165 agree with the required prefix. They would all give the same periodic completion, absent from the deletion sets. The source sets happen to be disjoint. Exactly 1,409 rules belong to the previous five-prefix cohort. Together the two studies exclude **1,948,738** distinct primitive 165-letter rules through turn onset 120,000. Incompatible translations exclude **137,063** of them forever.

For each subsequence, taking the earliest possible occurrence of its next letter in the source leaves at least as much room for the rest as any alternative. Thus retaining the original first 63 letters loses nothing even if a deletion could have started earlier. Repeating the earliest-occurrence choice and branching on L and R generates each distinct spelling once in sorted order. For an independent count the Python checker stores, for each partial spelling, the remaining suffix of each source still able to supply it. Summing over L and R counts the union. Repeating the calculation for each of the five previous prefixes measures the overlap.

To share the blank simulation, follow a sorted interval of spellings agreeing on the letters already read. The next new letter always has the next rank since a cell with j departures has read ranks zero through j−1. Partition the interval on that letter, using the size of each resulting interval as the weight of a stopped branch. The same block and translation tests apply. The 4,796 certified lag-812 outcomes cover 34 other orders, led by 2,080 for order 256 and 1,180 for order 276.

## An onset obstruction for every length

**For any of the 280 orders, turn onset is at least 4,639.** The corresponding position bound is 4,638. This holds for any compatible cyclic spelling, even with wrapped reads.

The [early checker](early812.cpp) uses the [blank-history search tree](../SearchTree.lean) principle. After the initial 63 letters it allows an arbitrary sequence of L and R at successive new ranks. Repeated reads at the same unwrapped rank always give the same letter. Every cyclic spelling is included by extending it periodically. At 4,800 moves the tree has 39,056,870 leaves with at most 151 letters used including the fixed prefix.

At each leaf, take the longest suffix of the turn history that occurs in any rotation of any of the 280 schedules. Build a tree of candidate strings in reverse order, up to length 192. The two complementary phases are rotations of one another. Reading each schedule backwards from all 812 possible end phases therefore supplies every suffix we need. A full 192-letter match would abort the check. The [maximum found](early812.txt) is 161 across all orders and also 161 for order 226 alone. A turn onset at or before 4,638 would have supplied a match of at least 162 turns. This supplies no general upper bound on onset.

## Reproduction

Run beside the earlier checkers with Python 3.10 or later and C++17. The finite results are outside Lean. The first two commands check the saved totals and coverage. Full replay uses the remaining commands. The last two searches together simulate over 150 billion moves after sharing common histories.

```sh
set -e
python3 -B delete226.py --check
python3 -B delete226.py --short-check
scratch=$(mktemp -d)
c++ -std=c++17 -O3 early812.cpp -o "$scratch/early"
python3 -B delete226.py --early > "$scratch/early.in"
"$scratch/early" < "$scratch/early.in" > "$scratch/early.txt"
diff -u early812.txt "$scratch/early.txt"
python3 -B delete226.py > "$scratch/delete.cpp"
python3 -B delete226.py --input > "$scratch/delete.in"
python3 -B delete226.py --short > "$scratch/short.cpp"
python3 -B delete226.py --short-input > "$scratch/short.in"
for test in delete short; do
    c++ -std=c++17 -O3 "$scratch/$test.cpp" -o "$scratch/$test"
    "$scratch/$test" < "$scratch/$test.in" > "$scratch/$test.txt"
    diff -u "${test}226.txt" "$scratch/$test.txt"
done
```

The deletion input has 570 header lines and the short-length input has 560. Each later query can run separately with the header retained. Concatenate results in query order. Deletion columns give source length, zero-based partition, partition count, source total, new inputs in this partition, matches, deadline-only cases, lag-564 and other lag-812 exclusions, unresolved guards, shared move count and individual order counts. For the short test the first five columns are replaced by rule length and supplied prefix. The early output lists clock, number of vertices in the reversed schedule tree, maximum prefix length, histories, simulated moves and both maxima.
