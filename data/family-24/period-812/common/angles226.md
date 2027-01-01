# Order 226 at 165 letters · All poses through 120,000 moves

[Common lengths](README.md) · [Earlier three entrances](suffix226.md) · [Queries and checks](angles226.py) · [Search](angles226.cpp) · [Results](angles226.txt)

**None of 655,360 rules has an order-226 translating tail starting by move 120,000.** The test allows every position, heading and cyclic phase, including entrances reached after the colours wrap. For 130,541 of these rules an incompatible translation rules out order 226 at all times. The second test below excludes both phases on particular diagonal rays for the entire cohort at all times, under the stronger exact-count condition.

Take the five distinct 148-letter prefixes of the order-226 rows in [shorter.csv](shorter.csv). The source is the first length in the file to supply that prefix. Append every possible sequence of 17 letters. All completions are primitive because the prefix already fails every proper period dividing 165. Many of these rules were already tested at one prescribed pose. The counts below refer to this experiment alone.

| Source | Only finite bound from test 1 | Certified lag 564 | Certified lag 812 in other orders |
|---:|---:|---:|---:|
| 166 | 117,658 | 93 | 13,321 |
| 167 | 130,814 | 104 | 154 |
| 168 | 57,018 | 33 | 74,021 |
| 170 | 88,440 | 30 | 42,602 |
| 177 | 130,889 | 117 | 66 |
| **Total** | **524,819** | **377** | **130,164** |

The lag-812 outcomes cover 56 cyclic orders. Orders 276 and 256 account for 74,995 and 40,833 rules respectively. The timing bound alone says nothing about later onsets for the 524,819.

## Test 1 · A necessary block anywhere in the turn sequence

Concatenate the two [turn schedules](rays.py) with splits (2,6,6) and (4,1,3). This gives a primitive 812-letter cyclic turn word. The generator checks all 560 ordered splits, validating primitivity and that only the two complementary phases share a cyclic word. Use the rotation beginning just after the first R, 24 L, R, 24 L, R pattern in the concatenation. Any order-226 tail starting by move 120,000 has this complete block somewhere in the first 120,000 + 811 + 812 moves. A rolling 64-bit suffix test selects candidates, followed by a comparison of all 812 letters. The five longer source rules give positive controls. A single matching block would require further verification.

The checker branches whenever a new letter is needed, in increasing index order. A stop after d letters accounts for 2^(165−d) completions. It retains the trace and restores the grid on backtracking. The spatial and count guards lie outside the time test. Any early guard without a separate certificate is counted as unresolved. There were none.

An earlier stop is allowed with a [translated-ray proof](suffix226.md#why-the-search-ends-soundly). The two lag candidates are 564 and 812. The checker verifies the equal incoming heading, nonzero displacement v and the identities A(z+v) = B(z) along every forward ray from a departure in the final block, with B and A the grids of departure counts before and after the block. Values outside the enclosing square are zero. These identities force repetition of all the old reads and turns after translation, including when some letters of the rule have yet to be specified. Lag 564 is incompatible with a primitive 812-turn tail. At lag 812 the checker tests every cyclic rotation for the target and separately classifies the block in the ordered-split dictionary. No target was found.

## Test 2 · Both phases on a ray of possible entrances

[Queries and history update](anchors226.py) · [Checker](suffix226.cpp) · [Results](anchors226.txt)

For each source the following table gives a point (x,y). Every rule in that row fails the exact east-facing entrance test at **every (x−k,y−k) with integer k ≥ 0**, in both phases and at every clock.

| Source | (x,y) | Split (2,6,6) | Split (4,1,3) |
|---:|---|---:|---:|
| 166 | (24,13) | 131,023 + 49 | 131,023 + 49 |
| 167 | (11,24) | 131,014 + 58 | 131,014 + 58 |
| 168 | (22,7) | 131,057 + 15 | 131,057 + 15 |
| 170 | (22,7) | 131,057 + 15 | 131,057 + 15 |
| 177 | (11,24) | 131,039 + 33 | 131,039 + 33 |

The two phase checks on a row use the same rules. Each column counts 131,072 completions split between excess departures and certified escapes. An escape is a verified translation away from the tested pose, as in the [earlier test](suffix226.md). The remaining checks end when some prescribed departure count would be exceeded. Of 340 escape checks, 338 certify lag 564. Both lag-812 checks concern the same previously identified [order-210 walk](suffix226.md#the-two-translations-at-lag-812). This is a finite computation outside Lean.

To pass from a single point to the entire ray, start at an exact entrance at any pose (u,v) facing east. The prescribed counts apply on the [zone](../../realisation/target.py), including its infinitely many required zeros. Run the first half in these local coordinates. For each phase the generator checks that every departure belongs to the zone, that its read uses the fixed first 63 letters, and that the endpoint is (1,1) facing east. The zone at (1,1) lies inside the original zone because y−x is unchanged and the x lower bound shifts east by one. The updated counts on it, translated back, equal exactly the complementary history. The finite comparison of nonzero entries suffices because the other cells in the new zone are still zero. Iterating k times would force one of the two excluded exact entrances at (x,y).

The same argument propagates the [earlier 145-letter exclusions](suffix226.md) to all upstream positions on their respective diagonals with the phase alternating at each step. Test 2 does not address modulo-only entrances, points farther along the ray, arbitrary diagonals or arbitrary headings. Test 1 does allow those, subject to its clock bound. Other prefixes remain open.

## Reproduction

Use a writable scratch folder. Only the two C++ searches are substantial. The five positive controls and 20 disjoint subtrees for test 1 can be run separately, keeping the same dictionary and concatenating output in input order. The ten queries in test 2 can also be run independently.

```sh
python3 -B angles226.py --check
python3 -B anchors226.py --check
scratch=$(mktemp -d)
c++ -std=c++17 -O3 angles226.cpp -o "$scratch/angles"
python3 -B angles226.py | "$scratch/angles" > "$scratch/a"
diff -u angles226.txt "$scratch/a"
c++ -std=c++17 -O3 suffix226.cpp -o "$scratch/anchors"
python3 -B anchors226.py | "$scratch/anchors" > "$scratch/b" 2> "$scratch/tails"
diff -u anchors226.txt "$scratch/b"
```

The all-pose summary columns are source, supplied prefix, candidates, clock stops without a certified translation, lag-564 exclusions, other lag-812 exclusions, unresolved guards, simulated steps with shared prefixes and order counts. Each group begins with a full-length control including its detected block offset. The downstream results use [the earlier format](suffix226.md#reproduction), first (2,6,6), then (4,1,3) for each source.
