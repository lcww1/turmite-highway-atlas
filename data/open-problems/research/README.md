# Progress on the open problems, 31 December 2026

[Register](../../../OPEN_PROBLEMS.md) · [Shorter period-812 witnesses and northbound tests](../../family-24/period-812/common/README.md)

See [first exits](sweeps/exits.md), [boundary counts](sweeps/gates.md), [25 forced returns](fresh.md), [the OP-06 sweep argument and Lean proofs](sweeps/README.md) and [the LLRRL column bound](columns.md).

The register still has eight open questions. The common length in OP-03 has a smaller upper bound. The work below separates verified finite calculations from hypotheses that would settle the other questions.

## OP-02 · A single missing block at length 54

[Conditional Lean proof](Middle54.lean) · [Replay record](pilot.txt) · [Reproduction](pilot.py)

For 52 Ls followed by RL, the first and last segments and the final strip test passed standalone Lean 4.34.1 builds and kernel replay. The first segment starts from the empty grid. The last starts at a **supplied grid**. The move-by-move computation below reaches that grid. The Lean proof still needs the intervening segments.

| Segments | Completed right turns | Status |
|---|---:|---|
| 000–018 | 18,677,760 | Replayed and joined from blank |
| 019–174 | 153,354,240 | Still needed |
| 175 | 158,464 | Replayed from the proposed input |
| Total | 172,190,464 | Conditional |

The original theorem `Pilot54.leastOfMiddle` joins the ends and proves least period 2,972 with translation (−2, 2) from move 9,352,001,986 **if** the named middle block holds. Its hypothesis is a finite grid computation with the two endpoints fixed. `periodOfMiddle` gives the classification statement under the same hypothesis. Both passed kernel replay with the usual three axioms. The joint reduction still has 18 lengths below 65.

[Part 001 and the join](After001.lean) have now passed [kernel replay](after001.txt). The unconditional theorem `through001` reaches the named end grid from blank after 1,966,080 right turns. This checks the interface between 000 and 001. That intermediate reduction covered 173 outstanding segments. The final strip at 175 remains conditional on reaching its starting grid. The standalone run groups segments in batches of eight and checks each join separately. It can establish a result for 54 only after all required parts, joins and the whole-case proof pass.

[The current prefix](Prefix54.lean) extends the verified join through part 018. Lean checked all 19 consecutive segments and the equality of adjacent grids. The theorem `through018` reaches the last of those grids from blank after 18,677,760 right turns. The theorem `leastAfter018` needs the remaining 153,354,240 right turns from this grid to the entry of 175. These counts refer to right turns, not total physical moves. The [record](prefix54.txt) lists source and object hashes for the added parts and the axiom and kernel checks on the join.

To reproduce, use the [pinned kit](https://github.com/lcww1/turmite-lean/tree/3bf9ef8bdfcd66e7cd3446fa6fec647aed75f240/studies/op02-campaign) through its check and prepare steps. In a fresh directory run the following with the two checkout roots and prepared work directory set to absolute paths.

```sh
python3 -B "$ATLAS/data/open-problems/research/pilot.py" "$LEAN_REPO" "$WORK"
python3 -B "$ATLAS/data/open-problems/research/advance54.py" "$LEAN_REPO" "$WORK" pilot
python3 -B "$ATLAS/data/open-problems/research/prefix54.py" "$LEAN_REPO" "$WORK" pilot 18
cmp join54-018/Prefix54.lean "$ATLAS/data/open-problems/research/Prefix54.lean"
```

These checks used the freshly built common modules. Of the 56 prepared imports, only Grouping.olean differed from the historical object register. Its source matched the kit. The prepared object had SHA-256 `6c9c758a82b0bcc499fe6897497280253b12a3f3b5671441b6ce75399f6d9979`, the registered object `a4b5d09e0aa175135779fe7a6f4e0c0704618c119e94bf88e44798f85a212a68`. No historical object was replaced. These checks do not qualify a machine, populate the production chain or replace the whole-case and joint checks.

### An independent check of all 175 grids

A [literal C++ replay](grids54.cpp) starting at the origin facing north matched **all 175** proposed intermediate grids. The [table](grids54.csv) gives the physical move, number of right turns, head coordinates, heading and nonzero support at each boundary. The first nineteen parts end at move 1,020,973,137. The input to part 175 occurs at move 9,343,389,676 with the head at (78,−378) facing north. After 172,190,464 right turns and the final left turns, the walk reaches (−657,679) facing south at move 9,352,001,986. This last row is the proposed entrance, immediately before the next right turn.

The simulator updates one cell per move, turning right exactly on prior colour 52. It compares each input immediately after a multiple of 983,040 right turns, while keeping its own grid throughout. It decodes each 12-bit field by taking its exclusive OR with 52, then subtracting the result from 52 modulo 54. It compares every stored colour, the square's lower-left corner, heading, move count and row limits. Matching the total number of nonzero cells rules out omitted nonzero support. The simulator also checks that it stays inside the allocated field. The support count excludes visited cells that have returned to colour zero.

**Period check.** Before emitting the entry row the checker copies the reached grid, runs another 2,972 moves and verifies the heading and displacement (−2,2). At every cell read during the block and every forward translate of that cell, it compares the starting colour with the ending colour one displacement ahead. Beyond the allocated field both grids are blank. This forward-closed set contains all sites the block reads, so the same comparison propagates to each successive copy. The block of directions has no proper divisor period. A shorter eventual period of position differences would give one by taking the greatest common divisor with 2,972. This proves computationally that the least lag is 2,972 and that this entrance suffices. The check does not determine the earliest possible entrance.

From this directory, use the prepared inputs and pinned repository above. The [wrapper](grids54.py) checks each file against the pinned register before running the replay.

```sh
scratch=$(mktemp -d)
c++ -std=c++17 -O3 -Wall -Wextra grids54.cpp -o "$scratch/grids54"
python3 -B grids54.py "$LEAN_REPO" "$WORK/inputs/.lake/finite-input/54" "$scratch/grids54" >"$scratch/grids54.csv" &&
    diff -u grids54.csv "$scratch/grids54.csv"
```

This tests all intermediate grids independently of the compressed generator. The result is computational. It supplies no missing Lean term and makes no change to the joint classification.

## LLRRL · A sufficient condition using partial retreats

[Two exceptional trips](two.md) are necessary between consecutive first records for m ≥ 3, in both the radius and the four signed coordinates. A [four-level calculation](four.md) also forces a retreat to m−4 between records m and m+1 of each signed coordinate for m ≥ 4. For the radius it gives the same retreat unless every cut around the square is crossed in that interval. The two calculations use finite sets of local histories with no bound on the duration of the walk.

The earlier [finite calculation on three levels](seams.md) forces the walk below m−2 before the first visit to m+1 for every m ≥ 3. It applies to the face radius and to each signed coordinate. At least one trip down to m−3 must return by a different edge or with a different pair of crossing colours from 2 then 3. The [checker](seams.py) exhausts local histories and rules out a consistent combination that avoids this trip.

The [two-ring argument](rings.md) gives four inward crossings from m−1 to m−2 between the first visits to m and m+1, for m ≥ 2. Its [finite checks](rings.csv) cover one million moves. The depth required in the following sufficient condition grows with m.

This is a paper argument for OP-01 and OP-08. The walk starts north on blank. Use the [active face and site conventions](https://github.com/lcww1/turmite-lean/tree/fb6557c6084774b0a7cbd8317e8fe777f7702b2b/studies/record-excursions). Let D be the maximum norm of the active face and let τ(n) be the first time D reaches n. The site and face radii differ by at most one. Left turns keep the face fixed. Right turns change it by a diagonal unit step.

**Sufficient condition.** For each n ≥ 16 for which τ(n+5) exists, consider the runs of consecutive times with D > ⌊n/2⌋, bracketed by times at or below that threshold. Require 200 completed runs of maximum **exactly n** by τ(n+5). Then the maximum site radius through T is O(log T), so the walk has no translating tail. This condition does not require the head to come home.

**Proof.** At a given n the runs are disjoint. At two heights n < n′, overlapping interiors would put the higher-threshold run inside the lower-threshold run. Its peak n′ would contradict the latter's maximum n. Thus their steps, including the crossing steps at either end, are disjoint. Adjacent runs may share a cut time.

Let M be the largest D through T ≥ 1. Set W = 28(1 + ⌊log₂ T⌋) and w = max(W, ⌈M/10⌉). For each n from 7w+3 through M−5, every selected run starts and ends at D ≤ 5w and reaches at least 7w+3. Clamp D − (5w+3) to [0, 2w]. Its variation during that run is at least 4w. A unit change needs a right turn at a site in the annulus of maximum-norm radii 5w+3 through 7w+3. The site is within one of both incident face radii. This is the argument of [Excursions.segment](https://github.com/lcww1/turmite-lean/blob/fb6557c6084774b0a7cbd8317e8fe777f7702b2b/studies/record-excursions/src/Excursions.lean) with a different inner boundary.

Tile that annulus by 24 squares of radius w centred at (2w+1)(i,j) for max(|i|,|j|) = 3. Their centres have norm 6w+3 > w+W. The [local bound](https://github.com/lcww1/turmite-lean/blob/fb6557c6084774b0a7cbd8317e8fe777f7702b2b/studies/record-excursions/src/Band.lean) bounds each square's switches by J(w) = 80w² + 6,320w + 249,690. Therefore

```text
4w · 200 · max(0, M−7w−7) ≤ 24 J(w)
200 M ≤ 1,880 w + 39,320 + 1,498,140 / w.
```

Since w ≤ W + M/10 + 1, the coefficient of M on the right after substitution is 188 < 200. Hence M = O(W). A nonzero translation would instead force linear displacement.

**Evidence and gap.** For n = 16–36 the [24-trillion-move data](https://github.com/lcww1/turmite-lean/blob/031e0adfe74ab3852f39f6e265264e25cd15580e/studies/before-read/evidence/twentyfour/arrivals.csv) give 6,270 eligible earlier home trips with peak n at openings n+5. Across these 21 rows the minimum is 215 at opening 35. Each home trip of peak n contains at least one of the required runs. This is a conservative finite check. The all-time requirement remains open. The next test is to count these partial retreats directly without conditioning on home returns.

For exclusion of a highway alone it suffices that the running maximum of D minus its current value be unbounded. On an eventually translating orbit with period p and shift v, D(t) differs from t‖v‖∞/p by a bounded amount, so the drawdowns would be bounded.

## OP-05 · One sum over LLRR shells

[Counter](flux.cpp) · [Ten checkpoints](sample.csv)

Use a prefix ending on a north-facing return to the origin, with m distinct pre-move sites. Use Manhattan shells. Let Aᵢ be the number of outward steps into shell i. Let hᵢ count off-axis visits that enter and leave shell i in the same radial direction, and bᵢ the number of distinct off-axis sites read there. For even e ≥ 8 put

```text
Yₑ = e(Aₑ₋₁ − Aₑ₊₁) − 2hₑ₋₁
S  = Σ (e−6)Yₑ.
```

**Conditional reduction.** If S ≤ C m² on every such prefix, then the discovery clock is quadratic. More generally S ≤ C m^q for a fixed q ≥ 2 suffices for a bound of order m^q. This allows signed cancellation between shells. The hypothesis is open.

On shell i there are Aᵢ+Aᵢ₊₁ visits. At any one site the arrival axis is fixed by parity. Off the axes, one turn sense reverses radial direction, the other passes through. In LLRR each occurs on at most half the visits plus one. On an axis a peak, meaning a visit from and back to the inner shell, is impossible because it would require a U-turn. Outward crossings minus those at the next cut equal peaks minus troughs. Consequently

```text
2hᵢ ≤ Aᵢ + Aᵢ₊₁ + 2bᵢ
Aᵢ ≤ 3Aᵢ₊₁ + 2bᵢ
(e−1)Aₑ₋₁ − (e+3)Aₑ₊₁ ≤ Yₑ + 2(bₑ₋₁ + bₑ).
```

Multiply the last line by e−6 and sum through the first empty outer shell, including e = R+1 for odd outer radius R. Every odd j ≥ 9 has coefficient j(j−5) − (j+2)(j−7) = 14. Shell 7 has coefficient 14 as well. Each occupied off-axis site is charged only once and e−6 ≤ m by connectivity. Thus

```text
14 Σ (Aⱼ for odd j ≥ 7) ≤ S + 2m².
```

The local factor-three bound fills in even shells and the fixed inner range. The move count is twice the sum of Aᵢ. The [lap result](https://github.com/lcww1/turmite-lean/blob/3057fceef86331d74a7713c15ca3543a84701c0b/studies/even-dilation/THEOREM.md) bounds visits per site within a lap, so an unfinished lap adds at most twice the territory up to that time. Applying the bound just before each next discovery gives the claim.

The ten checks start at the first north-facing return after reaching each doubling threshold from 128 to 65,536 sites. At the last, m = 65,692 and T = 48,047,284. The positive contribution was 1,769,653,736 and the magnitude of the negative one was 313,690,628. The resulting S/m² was about 0.337. This ratio increased over the sample. No uniform ceiling follows. The next question is what limits that increase.

## OP-06 · The four endings split into a straight run and a fixed path

[Checker](strips.py) · [Allowed starting colours at each site](allowed.json) · [Source records](https://github.com/lcww1/turmite-field-atlas/blob/06a4f642a058911fde0a5d2a0a92a03bbcd33b63/data/short-sweep/mechanisms/columns/transfer/parity.json)

The two words, in table order, are `LLRLRRLLLRLLLLLLLLLRL` and `LLRLRRLLLRLLLLRRLLLRR`. Start coordinates refer to the fixed path, relative to the arrival site. North is positive y. Parity refers to the distance on the departing edge.

| Word | Parity | Four-move repeats | Fixed path starts | Moves left | Sites | Sites with only one possible colour |
|---|---|---:|---|---:|---:|---:|
| First | Even | 207 | (−28, 10) east | 196 | 104 | 4 |
| First | Odd | 201 | (−28, 8) east | 220 | 106 | 3 |
| Second | Even | 215 | (16, −10) west | 164 | 81 | 3 |
| Second | Odd | 201 | (16, −12) west | 220 | 94 | 7 |

Each leading block reads 7, 4, 4, 7 and turns L, R, R, L. It advances two columns and restores the heading. It uses four fresh **positions within the passage**, which may have been painted earlier. No site of the fixed path lies on the incoming two-row lane strictly behind its start. Thus any number of these blocks can precede that path provided the corresponding two rows supply the required turns. Start 2b columns farther back for b blocks. The exact local duration is 4b plus the fixed duration.

To recover just the geometry, each site needs to produce its own sequence of turns on successive visits. A starting colour j is allowed exactly when cycling the rule from j reproduces that sequence. These tests are independent across sites by induction on steps. The JSON gives [x, y, allowed colours] for each fixed path. Colour zero alone cannot certify a virgin site. Matching the original read bytes or areas requires additional information.

This argument guarantees the local path given the labelled entry. It leaves open whether previous circuits create the required field, whether the head enters it before another edge event and when that happens.

## Reproduction of the finite checks

Use the linked source records as parity.json and arrivals.csv in a fresh directory. Set D to the absolute directory containing this report.

```sh
c++ -O3 -std=c++17 "$D/flux.cpp" -o flux
./flux >sample.csv
cmp sample.csv "$D/sample.csv"
python3 -B "$D/strips.py" parity.json allowed.json
cmp allowed.json "$D/allowed.json"
python3 -B "$D/retreats.py" arrivals.csv
```

The research used Codex agents for the shorter words and counting arguments. Claude Code suggested the signed shell weights. agy independently reviewed the face-distance argument. For the two-ring argument, Claude Code and agy flagged the corner-leaf case. Claude Code also reviewed the stronger four-crossing proof. The replay and proof records above specify which claims were checked by machine.
