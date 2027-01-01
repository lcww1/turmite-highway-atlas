# Order 226 at 165 letters · Three fixed entrances

[Common lengths](README.md) · [Queries](suffix226.py) · [Checker](suffix226.cpp) · [Expected output](suffix226.txt)

The test fixes a source prefix, the phase and the east-facing entrance pose from the corresponding order-226 record in [shorter.csv](shorter.csv). It tries **every** binary completion to length 165. For these three choices none reaches that exact unwrapped entrance, at any time.

| Source length | Split | Pose | Excess count | Escape | Total |
|---:|---|---|---:|---:|---:|
| 166 | (2,6,6) | (21,10) | 1,048,511 | 65 | 1,048,576 |
| 167 | (4,1,3) | (9,22) | 1,048,453 | 123 | 1,048,576 |
| 168 | (2,6,6) | (20,5) | 1,048,546 | 30 | 1,048,576 |

All three prefixes are distinct. Of the 218 escaping walks, 216 have a certified translation at lag 564 and two at lag 812. The first pass stopped at the guards to count excess departures and record the shared work. The escape checks for the first two trees ran on disjoint subtrees, split at the next one or two letters. The commands below perform both checks in one traversal per tree. No resource guard remains unresolved.

This is a finite computer-assisted exclusion for the designated poses. It leaves open another pose, another split phase, another prefix or an entrance relying on equality modulo the word length.

## Why the search ends soundly

Start from the blank grid. Branch on L and R when an unspecified letter is first needed. Before a cell can ask for letter j+1 it must have used all the earlier letters, so the queried indices form an initial segment. A stopped branch at depth d represents exactly 2^(165−d) completions.

Use the [unwrapped departure specification](../../realisation/target.py) with the corresponding split. Guard every site in its zone, including the prescribed zeros. Stop immediately before a departure that will first exceed its target count. At any earlier exact entrance, the head site would already have had its required count of nine, which would itself have triggered the stop. At the stop, test the pose and the sum of deficits. All deficits are nonnegative, so a sum of zero is exact equality throughout the zone. If the test fails, the next departure permanently rules out that entrance by monotonicity.

The other stopping conditions are a spatial guard, a clock of two million moves or a count of 4,096. Each requires a separate escape proof. For a final segment returning to the same heading with nonzero displacement v, write B and A for the grids of counts before and after it. For every site z departed from in the segment the checker verifies

    A(z + (k+1)v) = B(z + kv)    for all k ≥ 0.

Both grids vanish once the ray leaves the simulation box. Subtracting the segment's departures from A recovers B. The identities force the translated segment by induction on its reads. Applying that same segment of writes at the translated sites preserves the identities for the next copy. Each z lies strictly beyond the target pose in at least one signed coordinate of v, so no future copy can visit the pose. Any failed escape check leaves the branch unresolved.

## Reproduction

Run in this directory with a writable scratch directory. The first three queries are positive controls for orders 96, 136 and 206. Their certified clocks must be recovered. The summary columns are prefix length, x, y, order, excess-count exclusions, escape proofs weighted by completions, hits, unresolved, latest pre-excess clock, smallest residual sum at an excess-count exclusion and simulated moves after sharing prefixes. A residual of −1 means no such exclusion. The separate diagnostic file lists the tested tails and any unresolved cases.

```sh
scratch=$(mktemp -d)
c++ -O3 -std=c++17 suffix226.cpp -o "$scratch/suffix226"
python3 -B suffix226.py | "$scratch/suffix226" > "$scratch/results226.txt" 2> "$scratch/tails226.txt"
diff -u suffix226.txt "$scratch/results226.txt"
```

## The two translations at lag 812

A second check from blank finds exactly two matching split phases for each cyclic turn sequence among all 560 phases, testing all 812 rotations. Both walks translate by (−2,2). The two phases in each row describe the same cyclic order. Every listed start faces north.

| Source | Order | First split and clock | Complement and clock |
|---:|---:|---|---|
| 167 | 210 | (2,5,0) at 176,274 | (4,2,9) at 176,648 |
| 168 | 110 | (1,3,0) at 194,326 | (5,4,9) at 194,676 |

Run [tails226.py](tails226.py) with Python 3.10 or later to reconstruct both 165-letter rules from their 145-letter prefixes. The script matches their turn schedules and calls the independent [modulo-colour ray checker](rays.py) at all four entrances. This also establishes their least period. Neither walk realises order 226 in any orientation.
