# Reproducing the finite checks

[Results](README.md) · [Proof](Proof.md) · [Giant comparison](Giants.md)

Run the shell examples in the package root. Software used here includes Python 3.13, C++17 with Apple Clang, gzip and Bash. The core uses Python's standard library and requires Python 3.10 or later. Leave all assertions enabled, including C++ assertions. Use a fresh writable scratch directory outside the package. On managed research hosts run the commands through the local job launcher with scratch and output paths on the mounted research volume.

## Check the 79,546 directly

The independent verifier needs just [check_orders.cpp](check_orders.cpp) and [orders.txt.gz](out/spliced/orders.txt.gz). The following commands use `scratch` as a new directory.

```sh
mkdir scratch
gzip -dc out/spliced/orders.txt.gz > scratch/all-orders.txt
c++ -std=c++17 -O3 check_orders.cpp -o scratch/check_orders
scratch/check_orders < scratch/all-orders.txt > scratch/orders.log
head -3 scratch/orders.log
python3 check_catalogue.py out scratch
```

Expect 79,546 cyclic orders, 66 distinct least periods and a range from 168 to 1,240. The last, additional cross-check uses the period tables and tests the uncompressed SHA-256, `5a68e3362d5f044eda51f911c8f0ca661c3aeab6cd0690bea0e6ebe81db3d340`. The independently generated explicit input is 66,266,236 bytes before compression. Each line contains a one-based ID, an indicator for use of an extra diagonal section, initial heading and proposed turn word. The initial position is (0,0). The verifier checks the fixed drift and full histories without using the join graph.

## Obtain a seed

```sh
python3 example.py out/spliced/orders.txt.gz 255 --word LLRLRRL > scratch/path255.json
python3 family.py out/family.csv scratch/starts.csv
cmp scratch/starts.csv out/family-seeds.csv
```

`example.py` constructs a minimum witness, checks the minimum again by direct site histories, verifies two physical periods and outputs JSON. Every cell is [east, north, old label]. The selected order is cyclically cut and rotated to begin north at the origin. The old label can be nonzero under the head. Unlisted cells are zero.

`family.py` needs only [family.csv](out/family.csv) to recover and verify the 83 observed-source witnesses, including their least possible support at all cyclic cuts. The `original` column marks membership of the 70-order maximum from the paired long sheets. The compact [short list](out/short-list.csv) omits the turn strings. The two order number spaces in [orders.csv](out/spliced/orders.csv) and the compressed catalogue differ. The former covers the first 3,568 paths, the latter numbers all 79,546 after adding the remaining rows.

## Regenerate the construction

```sh
mkdir scratch/derived scratch/derived-work
cp out/family.csv scratch/derived/
bash build_splices.sh scratch/derived scratch/derived-work
python3 twojoin.py
```

`build_splices.sh` rederives the 3,568 paths with dual all-cut checks, enumerates the larger graph, writes its cycles, runs the independent verifier and checks the aggregate counts. The first-stage recipes record diagonal line IDs and their original coordinates. We reran this reconstruction in a separate directory starting from the 83 input records and compared all output files. The optional final command repeats the bounded two-row search against the 81 compatible observed orders. It uses a budget of five million recursive nodes. The recorded run finished the 20,458 pair tests with 12,302 nodes left.

## Recreate the survey

The full pipeline uses an unmodified archive of [lcww1/turmite-highway-atlas at 59de44e0](https://github.com/lcww1/turmite-highway-atlas/tree/59de44e0a0ede5b3f910556ffd12ec540877a132). With the commit available locally, set `ATLAS` to that repository.

```sh
mkdir scratch/atlas
git -C "$ATLAS" archive 59de44e0a0ede5b3f910556ffd12ec540877a132 | tar -x -C scratch/atlas
python3 scratch/atlas/tools/build_coverage.py --check
python3 one_sheet.py scratch/atlas
bash rebuild.sh scratch/atlas scratch/rebuilt
```

The archived validators in `one_sheet.py` run with their worker queue restricted to one. The proposal rosters in [sets](sets/) are part of the input. The main build is serial. Allow about 6 GiB of memory and 5 GiB of free scratch space, in addition to the Atlas source checkout. The three large raw label files are scratch products. All published numerical tables are regenerated apart from the optional Golly check. The included PNGs are browser renderings of the SVGs. Compressed streams can vary across gzip versions, so compare decompressed content.

- `paired.sh` reconciles coverage and original pilot ranks, extracts the archived event labels, and runs simulation, rank reconstruction, seed checks and the first comparison. The paired pipeline was also run twice in separate scratch directories. `audit.csv` and `route.csv` are the two score tables. `seeds.csv` and `recovered.csv` contain corresponding least-label solutions. `common.csv` uses raw ranks for large cases. `universal.csv` records the two giant checks.
- `extension17.cpp` and `extension_meta.py` reproduce the targeted 17-letter test. Then the same independent simulations and class reconstruction run on the longer cycle. `track17.cpp` validates three normalised starts under the same word. A complete billion-step stream of old-label bytes in either orientation has SHA-256 `9aae4e5f9f4712207f941441ddd297a25dab8cb8f81caa811f5f2ef95715095c`. The extracted 320,374,420-byte period begins at clock 58,839,770 and hashes to `9d3eb626ae86b4b4d8239fa93e1bffd75814e067eeeb66b9ef87db0785a0e34e`.
- `expand_prepare.py`, `expand_replay.cpp` and `expand.py` gather the additional 5,082 positive entries. The 796 literal replays use 3 periods after a source clock, plus one verified period. In [wider/input.csv](out/wider/input.csv), `reference` identifies the trace, follow-up sheet or repeated basis. For `replay` it gives the clock at the start of the verified period. Displacements there have incoming heading normalised to north.
- `carriers.py` gives the coverage-specific counts and exact prefix maxima. `sample` means both long sheets plus U. `expanded` means all positive entries through length 16 plus U. The counts without U are explicit in [counts.csv](out/counts.csv). The 17-letter input is the single extra trial only.
- The included [prior-report log](checks/prior17.log) gives input URLs and SHA-256 hashes for the original 200M, 500M, 510M and descriptor archives. With those pinned files, run `python3 prior17.py scratch/atlas 200M.csv.gz 500M.csv.gz 510M.csv.gz highways.csv.gz`. Later downloads can differ. The plans and local hash records document the order of the steps. They are not an independent timestamp service.

At the later [aed5467 revision](https://github.com/lcww1/turmite-highway-atlas/tree/aed54675d78193b62d7d457778925c6e870c4d6a), the only changes to the 65,535 coverage rows were 259 moves from replay to illustrated Atlas status. The paired inputs were unchanged. Use the pinned snapshot to match the exact status counts.

## Optional independent dynamics and UI

The local frozen Golly 5.0 bridge supports exact one-to-eight-letter rules only. It was used with the seven- and eight-letter words, including five paths involving added rows. With the bridge sources available and the pinned runner installed, the command copies the source into a fresh directory. The bridge's own memory guard remains active.

```sh
python3 check_golly.py "$BRIDGE" scratch/bridge out
node check_ui.cjs out
python3 render.py out scratch
```

Run commands that write to `out` only in a writable copy. The bridge script checks its own source and binary hashes and compares the complete decoded head and nonzero substrate against direct Python simulation after 2P + floor(P/3) moves. All 168 endpoints agree. Golly visited history was **not measured**. These independent checks supplement the finite proofs. The longer words were outside bridge scope. [Endpoint hashes](out/golly.csv)

The optional Node check verifies all interactive IDs against the explicit compressed cycles and simulates one period of every generated seed. The optional Playwright Chromium script checks control behaviour, one downloaded example and both desktop and mobile widths. The resulting HTML requires no network and no server.

