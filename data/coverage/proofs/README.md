# Rebuild the square and strip roster

From the Highway Atlas root run the following with Python 3.11 or newer.

```sh
python3 tools/verify_exclusions.py
python3 tools/evidence.py LRLLLRRLRLL
```

The first command compares the eleven original files here against the `proofs/` entries in the [previously published manifest](https://github.com/lcww1/turmite-highway-atlas/blob/v1.48.0/data/coverage/evidence/sources.json). It reconstructs every [roster row](../evidence/non-highway-roster.csv), including source lines and receipts, and checks the links from the full coverage table. Multiple certificates can cover one word. Each word counts once.

## What is available?

| Roster family | Distinct words | Evidence to inspect |
|---|---:|---|
| Clockwise square | 2,493 | [Phase survey](phase-hunt/atlas-status-all.csv), [openings](square-atlas/certified-openings.csv), [captures](square-search/certified-matches.csv) and [clock circuits](clock-squares/certified-circuits.csv). See also the [1,149 named witnesses](remaining-squares/certification.csv) and [85 later fits](phase-hunt/circuits.csv). |
| East square | 662 | [Eight early captures](llrll-captures/independent-endpoints.json), [31 further cases](east-atlas/certified-rules.csv), [619 census entries](east-complete/certified-rules.csv) with [closure hashes](east-complete/audit-index.csv), and [four later cases](east-residual/certified-rules.csv). |
| Widening strip | 69 | [Frontier, entry and growth parameters](atlas-growth/certified-rules.csv) and the corresponding [Lean witnesses](https://github.com/lcww1/turmite-lean/tree/e9352f3a74b5a93beb9fddc16df1a159bd3a9af3/studies/coverage/TurmiteLean/Highways/GrowingStrips/Witnesses). |

The 1,149-witness file, 85 fits and census audit index supplement the original extraction. Their receipt fields report historical checks. The full exports, large generated proof batches and compiled objects are outside this distribution. A digest identifies an input but cannot reconstruct it. The roster check tests the inventory. It does not establish the all-time dynamics by itself.

## Check an exclusion from blank

With Git and elan installed, use a fresh checkout of the [standalone Lean sources](https://github.com/lcww1/turmite-lean/tree/e9352f3a74b5a93beb9fddc16df1a159bd3a9af3/studies/coverage).

```sh
git clone https://github.com/lcww1/turmite-lean.git
cd turmite-lean
git switch --detach e9352f3a74b5a93beb9fddc16df1a159bd3a9af3
cd studies/coverage
lake build TurmiteLean.Highways.LRLLLRRLRLL
printf '%s\n' 'import TurmiteLean.Highways.LRLLLRRLRLL' '#print axioms TurmiteLean.Highways.LRLLLRRLRLL.literal_no_highway' | lake env lean --stdin
```

The literal ant visits opposite unbounded frontiers. Any eventually translating path has bounded extent on at least one side, so this excludes a highway. The conclusion leaves other properties of the walk open. The [project guide](https://github.com/lcww1/turmite-lean/blob/e9352f3a74b5a93beb9fddc16df1a159bd3a9af3/studies/coverage/README.md) gives separate targets for east squares and strips.

The [early endpoint comparisons](llrll-captures/README.txt) preserve the physical heading, position and nonzero board. Endpoint population cannot recover the number of sites ever visited.
