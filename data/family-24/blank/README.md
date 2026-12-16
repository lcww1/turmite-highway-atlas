# From the blank grid to the 332-step highway

For the five-letter rule `LLLRL`, [entered and least](BlankProof.lean#L1693-L1697) prove the following with no entrance hypothesis.

* At physical time 8,817,704,198, starting on the blank grid at the origin facing north, the head is at (1083, −1441) facing south. The triple is (0,1,0) with complement (0,0,3).
* The orbit from this time is a highway with **least period 332** and displacement **(2, −2)**. The two blocks take 158 and 174 moves.

The theorem identifies a particular block boundary. For the earlier onset measurements see the [original plate](../../../rules/05/LLLRL.md). This proof concerns one blank start. The [general count and edge theorem](../../../FAMILY24.md#lean-proofs) cover the seeded construction for every length from five.

## What the kernel checks

1. The [compressed machine](https://github.com/lcww1/turmite-lean/blob/56b2de7639d43bfc49d7fc929bc225a9afd0a76f/TurmiteLean/Highways/SingleRight/QuickSound.lean) groups whole four-left circuits and counts right turns. It retains the physical clock. The terminal observation includes the remaining left turns before the next right.
2. The C++ program proposes starting grids. Each part proves a transition from its complete proposed grid. [FiveParts.lean](FiveParts.lean) proposes intermediate rows compactly, sometimes as an earlier row XOR a shifted change. Every block equality goes through Lean’s kernel. Each part begins and ends with full row numerals.
3. There are 53,752 kernel blocks of at most 32,768 right turns. Every part except the last has 1,048,576 right turns. The last has 757,110. The [segment table](segments.csv) records the boundaries and proposal SHA-256 values. The hashes are for reproducibility. At each join, Lean checks the grid itself, including the pose, clock, row stacks and guard. The first part starts with an empty tape. The offset 1,984 is an encoding coordinate.
4. [Endpoint.lean](Endpoint.lean) reads the last part’s output, verifies the [finite observation](https://github.com/lcww1/turmite-lean/blob/56b2de7639d43bfc49d7fc929bc225a9afd0a76f/TurmiteLean/Highways/SingleRight/Observe.lean) with bound 690 and converts the result to the exact entrance predicate. The proof of the region outside the finite test uses the limit of the stored rows. [BlankProof.lean](BlankProof.lean#L1688-L1701) joins all the parts and uses the [second highway theorem](https://github.com/lcww1/turmite-lean/blob/56b2de7639d43bfc49d7fc929bc225a9afd0a76f/TurmiteLean/Highways/SingleRight/SecondHighway.lean) for propagation and leastness.

The [kernel log](kernel.txt) reports only the standard Lean principles `propext`, `Classical.choice` and `Quot.sound`. Each segment and the full join were checked during compilation. The [additional replay](support.txt) covers the 54 supporting modules. The code uses no native decision oracle. The published tape snapshot, the Golly tests and the earlier classification starting at length seven supply no assumptions to these theorems.

## Rebuild

Use a fresh scratch checkout of [TurmiteLean at 56b2de76](https://github.com/lcww1/turmite-lean/tree/56b2de7639d43bfc49d7fc929bc225a9afd0a76f) with its pinned Lean 4.34.1 toolchain. The 37 upstream modules used in the atlas’s earlier general proof are byte-identical at the two pins. The commands below run from that checkout. Set `atlas` to the absolute path of this atlas. Use Python 3 and C++17.

Allow several hours, at least 110 GiB of free scratch space and substantial RAM for the final join. The atlas run used a 48 GB M5 Pro with up to 12 workers. Reduce the worker count for smaller systems. Run under the storage and job rules of your host.

```sh
set -eu
test "$(git rev-parse HEAD)" = 56b2de7639d43bfc49d7fc929bc225a9afd0a76f
src="$atlas/data/family-24/blank"
cp "$src/FiveParts.lean" TurmiteLean/
cp "$src/parts.py" "$src/join.py" "$src/Endpoint.lean" "$src/BlankFive.lean" .
lake build TurmiteLean.FiveParts TurmiteLean.Highways.SingleRight.Observe
c++ -O3 -std=c++17 "$src/emit.cpp" -o emit
mkdir proposals
./emit proposals 5 1984 4320 1761316214 1048576
python3 -B parts.py --workers 10 --reserve 20
python3 -B join.py
```

The emitter should print `8817704198 1083 -1441 2 -2127 1656`. The scripts generate 1,680 small source modules and insert their imports into the [template](BlankFive.lean) to produce [BlankProof.lean](BlankProof.lean#L1688-L1701). Run `cmp BlankProof.lean "$src/BlankProof.lean"` to compare the generated source with the published one. Use `python3 "$atlas/tools/verify_family24.py" --proposals "$PWD/proposals"` to verify all the proposal hashes. After an interruption in the same scratch build, `parts.py` checks the saved source and object digests before resuming. Begin with an empty scratch build for independent verification or after any change to dependencies. The final invocation checks the assembled theorem without persisting another large copy of all joins. The [recorded output](kernel.txt) includes both axiom reports.

For an additional replay of the support files, use `lake env leanchecker --verbose $(cut -d' ' -f2 "$src/support.txt")`. To reproduce the [two negative controls](controls.txt) after compiling the parts, run the following. Both inputs must be rejected by the kernel. One changes the blank offset by one, and the other skips the second part.

```sh
cp "$src/BadOffset.lean" "$src/BadSeam.lean" .
for f in BadOffset BadSeam
do
  if lake env sh -c 'export LEAN_PATH="$LEAN_PATH:$PWD"; lean -s 131072 "$1.lean"' sh "$f" >"$f.log" 2>&1
  then
    exit 1
  fi
  grep -F '(kernel) application type mismatch' "$f.log"
done
```

The proposal writer adapts [finite.cpp](https://github.com/lcww1/turmite-lean/blob/56b2de7639d43bfc49d7fc929bc225a9afd0a76f/scripts/single_right_classification/finite.cpp) to permit the parameter $m=3$. The row representation adapts [QuickChunks.lean](https://github.com/lcww1/turmite-lean/blob/56b2de7639d43bfc49d7fc929bc225a9afd0a76f/TurmiteLean/Highways/SingleRight/QuickChunks.lean). Both programs provide candidate values. The kernel checks the transition proofs and all joins.
