# How to read and check a highway

## The walk

The first letter is the turn on symbol 0. At each move the ant reads its cell, turns left or right through 90°, writes the successor of the old symbol modulo the literal word length, and advances one cell. Time 0 is the untouched lattice. Time *t* means that exactly *t* moves have finished. The ant begins at (0, 0) facing north. Positive x points east and positive y north. Headings 0, 1, 2 and 3 are north, east, south and west.

A highway translates a periodic sequence of head positions by a fixed, nonzero lattice vector. Its painted trail can accumulate behind it. The plates draw the edges traversed by the head. A line may have been traversed many times. Both panels have equal horizontal and vertical scale, with a separate lattice scale bar for each enlargement.

## Three onset steps

Fix the certified least period *p* and drift *D*. The **path onset** is the first time from which every position at *t + p* equals the position at *t* plus *D*. The **pose onset** also requires equal incoming headings. The **full-event onset** additionally requires equal old symbols. For a fixed literal rule, the old symbol determines the new symbol and the turn. These clocks can differ considerably. The period-1,888 east-frontier rule has path onset 3,250,032,716 and full-event onset 3,250,033,458. [Its plate and evidence](rules/14/LLRLLLLRLLRLRR.md)

Each `data/traces/WORD.csv` starts at the full-event onset. Its rows are departures, indexed from phase 0. The move following the final row lands at the phase-0 position translated by *D*, facing the phase-0 heading. A suffix-covered word uses the file named by its `trace_rule`. Its write at any departure is `(read + 1) % length` for its own literal length.

## Checking an infinite tail from finite data

1. Replay the literal word from blank through a proposed entrance and one further period. Record the initial and final tapes, plus every preshift departure cell of that block.
2. Check that the final head is at the translated initial position with the same heading. From each departure cell *z*, inspect all future translates *z + kD*, for integers *k ≥ 0*. On their union, the initial symbol at each cell must equal the final symbol one displacement farther forward.
3. This union contains a whole block and is closed under forward translation. The equality makes every read in the next block agree with its predecessor after translation. Its writes and moves therefore agree as well. Induction gives every future copy. The ray comparison is finite because both measured tapes have finite support.
4. Compare the direction cycle against every proper divisor of *p*. An eventual positional translation must preserve the cyclic sequence of unit edges. A primitive direction cycle forces any such lag to be a multiple of *p*.
5. Reverse the deterministic history from the sufficient entrance. Moving back one edge recovers the previous cell. Decrementing its symbol and undoing its turn recovers the previous heading. For each clock, the first mismatch encountered against the event one period ahead identifies the last failed comparison. Its successor is the exact onset. If comparison holds all the way back, that onset is zero. The checker then repeats the forward-ray test at the recovered full-event onset.

The C++ checker uses a 32,768-square zero-initialized allocation and checks its guard before advancing. The finite replay must fit in this allocation. Outside the replayed support the initial and final tapes are blank. The ray induction describes the unbounded lattice. All listed replays completed inside the allocation.

For a rule page with period `P`, signed drift `DX DY` and full-event onset `T`, run the command below. Standard error gives the three onsets in path, pose and full-event order. Standard output is the complete period CSV. Run times depend primarily on the blank-start clock. The latest case replays over 81 billion moves.

```sh
c++ -O3 -std=c++17 tools/replay.cpp -o replay
./replay RULE P DX DY T > period.csv
```

## Prefix families

There are 86 proved openings. In a prefix certificate, store the raw number of departures from each cell and check that every symbol used to choose a turn is less than the length of the opening. At the certified entrance and one period later, the future-ray equality holds for raw counts. Thus all future reads stay within the opening too. Any finite suffix gives the same position, heading and read sequence from blank. Its symbol written on the last departure from a site can depend on the suffix length.

The standalone Python checker verifies this raw-count induction and all three onset steps for each of the 86 families. It also checks the complete set of suffixes through length 16, the primitive direction cycles, the trace geometry and every catalogue-to-plate mapping. [Run or inspect the checker](tools/verify.py)

## Cross-checks against the archived work

The original 81 survey cases passed two finite propagation checkers, with separately checked blank-start ancestry. The sixteen east-frontier records and the 86 prefix entries have Lean declarations. The period-17,552 corroboration has a separate translated-trace certificate. The public C++ checker supplies a common, independent way to check the mathematical result directly from each literal start. The archived source digests identify the earlier evidence, which can start much later than the exact onset. For prefix records the digest identifies the Lean atlas module, for east-frontier records the certified-rule table, and for survey and long-period records the original per-rule certificate.

For the original onset atlas, 184 literal representatives were replayed from blank. Two separately replayed suffix members agreed with their shared prefix plate, leaving 182 distinct plates. We compared every archived survey and long-period witness departure with the new trace at its original physical clock and coordinates. All 50,840 archived departures for the sixteen east-frontier cases also matched. Native Golly 5.0 independently reproduced the head and every nonzero cell at three short blank-start endpoints. The endpoint checks measure the instantaneous lattice. [Validation counts and Golly endpoints](data/validation.json) · [Original proof records](data/proof-records.json)

To regenerate every plate, install Pillow and run `python3 tools/render.py`. To regenerate one, append its literal word to the command.

## Shape comparisons

The geometry review compares the repeating unit-edge set and the chronological turn cycle separately. The shape checker uses both a minimal spatial repeat and an independent common-strip comparison on each cited pair. [Definitions, results and reproduction](SHAPES.md)

## Short-rule release

For v1.2.0 we read numbered assignments 1–255 in the June 2023, September 2026 and November 2026 volunteer maps. These numbers represent each L-first word of lengths 1–8 exactly once. We replayed each of the 30 missing positive assignments from blank in the volunteer spelling to find a certified entrance. We then started again with its literal atlas word facing north. Complementing a word reflects the east coordinate and leaves north unchanged. The literal replay certified propagation, the least period, the three exact onsets and every departure printed on the plate. [Dated assignments](data/short-rules/volunteer-map.csv) · [Sufficient entrances, source rows and drawing groups](data/short-rules/comparisons.csv)

We compared the additions with all 182 v1.1.0 plate traces, reducing each infinite edge pattern to its shortest spatial translation. We compared the primitive ordered turn cycles separately. Within each comparison we selected the shortest, then alphabetically first, existing plate as the representative, giving precedence to v1.1.0. The new plates add ten footprints and fifteen ordered traversals. McNamara’s published cycles match every addition under phase and reflection. [Gallery](catalogue/short-highways.md)

Native Golly 5.0 ran each literal word from blank to one period past its full onset or to 100,000 moves, whichever came first. An independent sparse simulator agreed on the physical head position, incoming heading and every nonzero substrate cell at all 30 endpoints. The endpoint checks cover the walk up to the stated clock. Infinite propagation follows from the forward-ray certificates above. The public checker reconstructs the canonical endpoint digests and compares the atlas traces and drawing groups offline. [Golly endpoint records](data/short-rules/golly-endpoints.json)

```sh
c++ -O3 -std=c++17 tools/replay.cpp -o replay
python3 tools/verify_short_rules.py --replay ./replay
```

To check the original source rows as well, supply `--mcnamara PATH` pointing to a checkout at commit `a9dfa4db41fd804621538207b652c955bd8db982`. Supply `--november-map PATH` to verify the digest of the compressed volunteer map and compare its first 255 assignments.

## Shape index

The index computes a canonical infinite edge pattern once for each plate, then assigns every literal rule through its certified trace representative. A drawing ID hashes the shortest spatial translation and the sorted undirected edge set in that translation cell. A traversal ID hashes the primitive turn cycle after minimizing over phase and whole-word reflection. Full SHA-256 identifiers are in the downloadable tables. Shape page URLs use the first 20 hexadecimal characters of the drawing ID. They stay the same when a shorter rule or another traversal joins a drawing. The displayed representative is the shortest atlas plate word, with alphabetical order breaking ties. [Drawing table](data/shapes.csv) · [Rule and traversal memberships](data/shape-members.csv)

Each atlas traversal lists its literal rules. Separate links identify volunteer comparisons checked during the shape review, including words outside the atlas length range. Rule, traversal and drawing priority refer to the sources reviewed. The figures count the distinct drawings and traversals represented by **atlas rule cards**. [Verification and comparison scope](SHAPES.md)

The candidate inventory contained 826 rules and 373 drawings absent after v1.2.0. The first expansion takes the shortest representative of a missing drawing, breaking ties alphabetically. Membership here refers to the reviewed inventory and atlas. We replayed both inventory rules sharing that drawing from blank, tested forward propagation, and checked their three exact onsets, the source cycles and the equality of the infinite edge sets. The two added rules have lengths nine and ten. The long comparison also replays a 29-letter volunteer word in its physical orientation. [Two-rule evidence](data/shape-index/first-addition.json) · [Long comparison evidence](data/shape-review/long-comparison.json)

```sh
python3 tools/build_shape_index.py --check
python3 tools/verify_shape_expansion.py --replay ./replay
python3 tools/long_traversals.py
```

Run the index builder without `--check` to regenerate its HTML and tables after adding a certified trace. Supply `--mcnamara PATH` to the expansion checker to compare the source rows directly in the pinned checkout. To regenerate the aligned long comparison with Pillow, use `python3 tools/long_traversals.py --render data/shape-review/long-traversals.png`.

## The period-332 highway

For each of `LLLRL`, `LLLRLLLLRL` and `LLLRLLLLRLLLLRL`, the forward-ray verifier starts on its own zero lattice. At move 8,817,704,939 it checks the translated head and tape on all forward rays for displacement (+2, −2). Reversible stepping locates the last failed comparisons. The verifier checks the rays again at the first full event and rejects every proper divisor of 332 as a heading period. A separate forward implementation, storing departure counts modulo 30, recovered the same three onset clocks for each literal. The 332-step CSVs retain each literal’s absolute position, incoming heading and read state. The positions and headings agree throughout. The three read sequences differ. [Certificates and trace digests](data/period-332/certificate.json)

To test which words can follow this ordered route, translate the recorded period backwards and forwards by its displacement. For each site in the central period, concatenate every departure turn from that site in chronological order. Only finitely many translated copies can touch it, bounded by the width and height of the period trace. Far enough along a translating highway, the corresponding site lies beyond the finite transient. Its departures therefore read the candidate word cyclically from its first letter. The site (1,078, −1,437) in the central copy has 27 departures across these copies and forces the opening `LLLRLLLLRLLLLRLLLLRLLLLRLLL`, or the whole complement for the reflected traversal. Enumerating lengths 1–16 leaves exactly the three L-first spellings above. This identifies the rules that can take this particular ordered route. The drawing also admits other routes. [Executable enumeration and source checks](tools/verify_period332.py)

Native Golly 5.0 independently reproduced the five-letter blank endpoint at 100,000 moves. At the full onset, a separate blank replay exported a 13-by-13 rectangle in the original coordinates. The recorded next 664 moves stay inside it. Induction therefore allows all cells outside it to be omitted for this check. Golly started from that finite seed at the recorded clock, took two periods and matched the expected head and every nonzero cell in the cropped evolution. The all-future conclusion comes from the forward-ray proof. [Finite Golly seed](data/period-332/golly-seed.json) · [Endpoint hashes and crop bounds](data/period-332/certificate.json)

Run `python3 tools/verify_period332.py` for the offline comparisons. Passing `--replay ./replay` to the same verifier recomputes all three proofs from blank, including the full transient of each word.

To independently reconstruct the late Golly seed, compile and run the forward-only checker. It walks from blank once, stores counts modulo 30 and checks each spelling’s actual read state modulo its length.

```sh
cc -O3 -std=c11 tools/check_period332_forward.c -o /tmp/check_period332_forward
python3 tools/verify_period332.py --forward /tmp/check_period332_forward
```

## The two period-220 LLRLRL traces

The [journal comparison](data/period-220/README.md) gives the three last failed comparisons, the forward-ray proof, a separate ten-billion-update replay, and a column argument checking the prepared family in Figure 14 for arbitrary link count. Run `python3 tools/verify_llrlrl.py --replay ./replay` after building the usual C++ checker. [Blank-start plate](rules/06/LLRLRL.md)

## The period-340 highway

Each literal starts on a blank lattice. At step 2,380,779,954 the finite forward-ray test proves continuation with period 340 and drift (+2, +2). The heading word has least period 340. A backwards comparison locates the last failure for each onset. Time counts completed moves before the current cell is read.

| Rule | Position | Position and heading | Full event |
|---|---:|---:|---:|
| [LLLLLRL](rules/07/LLLLLRL.md) | 2,380,778,934 | 2,380,778,935 | 2,380,779,256 |
| [LLLLLRLLLLLLRL](rules/14/LLLLLRLLLLLLRL.md) | 2,380,778,934 | 2,380,778,935 | 2,380,779,272 |

The fourteen-state counter at each cell reduces modulo seven to the shorter counter. Both prescribe the same turn, so the complete head paths agree by induction. Compare reads with their translates 340 moves later. From the seven-state onset there are two remaining discrepancies in fourteen states. At step 2,380,779,270 the reads are 13 and 6. At 2,380,779,271 they are 7 and 0. Reduction modulo seven erases both discrepancies.

**Which spellings are possible?** Take the seven-letter trace and translate it by all integer multiples of (+2, +2). Record the departures from (209, 999) in chronological order. Only finitely many copies can intersect that cell, bounded by the coordinate spans of a period. A sufficiently far forward translate of this cell has the same list of departures and lies beyond the finite transient. Its first departure therefore reads state zero. The [28 departures](data/period-340/certificate.json) force four copies of LLLLLRL, up to reflection. Among the 65,535 L-first words of lengths 1–16 only the two words in the table have periodic extensions beginning that way. This argument concerns this ordered traversal. Other orders can cover the same edges.

**Independent checks.** A separate forward C walk counts departures modulo fourteen on a guarded array. One move before path onset it saves a 65 × 65 square centred on the ant. The next 1,019 departures stay strictly inside it. The Python check reconstructs both sets of onset comparisons and two periods of each physical trace. Native Golly 5.0 independently matched the seven-letter state after 100,000 moves from blank and after 1,019 moves from the [reduced local seed](data/period-340/golly-seed.json). The comparison uses the exact head and nonzero cells. It covers the sampled endpoints only. The from-blank propagation proof for each spelling uses the C++ checker.

~~~sh
c++ -O3 -std=c++17 tools/replay.cpp -o /tmp/atlas-replay
cc -O3 -std=c11 tools/check_period340_forward.c -o /tmp/atlas-forward
python3 tools/verify_period340.py --forward /tmp/atlas-forward --replay /tmp/atlas-replay
~~~

Without arguments the checker uses the archived neighbourhood, traces, source rows and Golly endpoint hashes. Add --mcnamara PATH to compare the board record and turn sequences against the [pinned source checkout](https://github.com/timClicks/turmite-autoresearch/tree/a9dfa4db41fd804621538207b652c955bd8db982). [Scope of the source review](SOURCES.md#the-period-340-report)

## The 40-edge drawing

All three literal replays start facing north on a blank lattice. At the witness time the forward-ray test proves continuation. The checker then reverses to the last failed translated comparisons, certifies the first repeating full event and tests the heading cycle for a shorter period.

| Word | Path | Heading | Full event | Period | Drift (east, north) | Witness |
|---|---:|---:|---:|---:|---|---:|
| [LLRLRLR](rules/07/LLRLRLR.md) | 1,880,688,044 | 1,880,688,045 | 1,880,688,045 | 196 | (+2, −2) | 1,880,688,632 |
| [LLRLRLRLLRLRLR](rules/14/LLRLRLRLLRLRLR.md) | 1,880,688,044 | 1,880,688,045 | 1,880,688,045 | 196 | (+2, −2) | 1,880,688,632 |
| [LLLLLLLLLLRLRLLR](rules/16/LLLLLLLLLLRLRLLR.md) | 3,780 | 3,781 | 3,782 | 880 | (+4, +4) | 7,920 |

The longer period-196 spelling reduces to the shorter one modulo seven at each cell. This proves identical head paths by induction. At the first periodic position, the incoming headings 196 moves apart are south and north, and the reads are 3 and 4. One move later both comparisons settle. The two spellings share one plate, with different physical reads at 62 phases. The [certificate](data/period-196/certificate.json) includes separate trace digests.

**Independent checks.** The C walk starts from blank, keeps the fourteen-state counter and checks the array boundary on every move. It exports a 65 × 65 neighbourhood at step 1,880,688,043. The next 590 moves stay inside this square, spanning both onset comparisons and three complete periods. Native Golly 5.0 matched the seven-letter rule at 100,000 moves from blank and at step 1,880,688,633 after starting from the [reduced local seed](data/period-196/golly-seed.json). These endpoints check the head and nonzero support. The propagation proof comes from the full blank replays. The Python checker separately runs the 880-move rule from blank to step 7,920.

**Literal compatibility.** Translate a period in both directions by the drift. For each cell in the central copy, collect every departure in chronological order. Only a finite interval of translations can intersect the period’s coordinate bounds. Far enough along the strip, every translated cell starts blank and avoids the transient. Its turns must be a prefix of the infinitely repeated rule or its mirror. The longest such lists force 17 letters for period 196 and 42 for period 880. In particular (924, −247) in the 196-step trace forces LLRLRLRLLRLRLRLLR. Each trial length from one to sixteen fixes one possible L-first word. Checking its repetition leaves exactly the three literals above across these two orders. The eight archived 324-turn orders have no compatible word in that range. This argument applies only to the orders tested.

~~~sh
c++ -O3 -std=c++17 tools/replay.cpp -o /tmp/atlas-replay
c++ -O3 -std=c++17 tools/shape_replay.cpp -o /tmp/atlas-numbered
cc -O3 -std=c11 tools/check_period196_forward.c -o /tmp/atlas-forward
python3 tools/verify_period196.py --replay /tmp/atlas-replay --forward /tmp/atlas-forward --numbered /tmp/atlas-numbered
python3 tools/build_shape_index.py --check
~~~

Without options the checker uses the bundled traces and saved neighbourhood. Add --maps DIR to verify the two earlier 196-move assignments in the 200M, 500M and 510M csv.gz maps with the [recorded digests](data/shape-review/search.json). [Prior records](SOURCES.md#the-40-edge-drawing) · [Edge comparison](SHAPES.md#the-40-edge-drawing-in-v170)

## One right turn in the rule

Take a word of length *n* with all letters L except the penultimate R. The [eleven literal certificates](data/single-right/certificate.json) cover lengths 7 through 16 and the doubled eight-letter word. Each physical trace starts at its first repeating full event. The C++ checker starts from blank, verifies the forward-ray condition, locates the last failure of each comparison backwards and proves minimality using the heading word. For length nine the original billion-move witness lies beyond the checker’s allocation guard. The local rerun uses the earlier entrance at 756,290,612, three periods after the first full event. Both witness times are retained.

**An identity for ten measured cycles.** Start at a right turn and count left turns up to the next right turn, wrapping across phase zero. All ten words have 42 right turns per highway period. For each gap write its length as *4q + r*, with *0 ≤ r < 4*. Four consecutive left turns close a unit square with the incoming heading restored. Keep the R and *r* left turns in each gap. The ten reduced cyclic words are equal up to phase. Each is a 34-turn word repeated twice. The ten sums of *q* are 68, 82, 96, 110, 124, 138, 152, 166, 180 and 194. Therefore each verified period is *68 + 4(14n − 30) = 56n − 52*. This geometric deletion does not preserve the tape and supplies no propagation proof for another length.

**Independent clocks.** A guarded C walk reads the literal counter before turning. Starting one move before positional onset, it emits enough events to recompute all three comparisons and check three full periods. For length eight it saves a 65 × 65 neighbourhood after 5,731,780,242 moves of the doubled rule. Projecting modulo eight recovers the short state. All 1,586 subsequent moves stay inside the crop. Native Golly 5.0 matched the eight-letter head and nonzero cells at 100,000 moves from blank and at 5,731,781,828 from the [local seed](data/single-right/golly-seed.json). These are endpoint checks. The last unequal short reads are 2 and 4 at step 5,731,780,412 and one period later. The long reads there are 2 and 12. Both words therefore start full-event repetition at 5,731,780,413. The two traces differ in their physical read states at 160 phases.

**Reproduction.** The quick check reads the archived events and source records. Each optional executable below adds independent work. The long replays include the length-16 walk past ten billion moves.

~~~sh
python3 tools/verify_single_right.py
c++ -O3 -std=c++17 tools/replay.cpp -o /tmp/atlas-replay
cc -O3 -std=c11 tools/check_single_right.c -o /tmp/atlas-forward
c++ -O3 -std=c++17 tools/shape_replay.cpp -o /tmp/atlas-numbered
python3 tools/verify_single_right.py --replay /tmp/atlas-replay --forward /tmp/atlas-forward --numbered /tmp/atlas-numbered --field-replay /tmp/atlas-replay
~~~

The optional --field and --mcnamara arguments take checkouts of the [Field Atlas](https://github.com/lcww1/turmite-field-atlas/tree/418d722c3c4c8c0fc264b9e171241bf27ced81c0) and [turmite-autoresearch](https://github.com/timClicks/turmite-autoresearch/tree/a9dfa4db41fd804621538207b652c955bd8db982). Use --dumps with the directory containing the exact two compressed volunteer files identified by digest in the certificate. The live downloads can change. [Source review](SOURCES.md#one-right-turn-in-the-rule)

## The 80-edge drawing

**Blank starts.** The [certificate](data/period-564/certificate.json) records separate replays of `LRRRLRRL` and `LRRRLRRLLRRRLRRL`. The C++ checker starts on a blank lattice, checks translation of the forward rays at move 9,528,889,344 and works backwards. The last failures of the position, pose and full-event comparisons occur at 9,528,886,229, 9,528,886,230 and 9,528,886,480 respectively. Each first match that persists is one move later. The checker repeats the propagation test at the first full event and excludes every proper divisor of 564 using the incoming headings.

**Independent check.** A guarded forward-only C simulation runs the sixteen-letter spelling to the move before positional onset. Reducing its counters modulo eight recovers the short state. We saved the [65 × 65 neighbourhood](data/period-564/neighbourhood.json) around the head, then checked both sets of comparisons across another 2,258 moves. Every departure stays strictly inside that neighbourhood. The last unequal short reads are 3 and 2 one period apart. For the long spelling they are 11 and 10. Native Golly 5.0 checked the eight-letter rule at move 100,000 from blank and at 9,528,888,487 from the [projected local seed](data/period-564/golly-seed.json). The head and nonzero cells matched at both endpoints. The second comparison concerns the local continuation only. Neither endpoint measures visited history.

**Numbered replays.** We selected all rows assigned to IDs 18,992 and 19,347 in the [28 November map](https://langtonsant.es/downloads/db/510M.csv.gz). Each row supplies a literal word, tested from blank by the numbered walker. We tested propagation at increasing clocks with a first limit of 110 million moves, then retried the 71 outstanding cases with a limit of 510 million. All passed. The [compressed table](data/period-564/volunteers.csv.gz) gives each successful clock and turn cycle. A clock in this table is a witness to propagation. It can fall later than onset. The four named examples have separate onset traces. We grouped the 1,515 cycles up to phase and L/R reflection. For each distinct cycle we checked the drawing independently using edges in a common translation strip.

**Counting short routes.** Align the two cycles at the same point and heading. We compare all 564 cyclic shifts in each orientation. Counting routes identifies starts related by a whole drift (−4, +4), so the pair (x + y, x mod 4) locates a site. Attach the next one, two or three compass directions, continuing into the following copy when necessary, and count the resulting keys. This uses the full displacement, twice the shortest spatial repeat. The [shape notes](SHAPES.md#the-80-edge-drawing) give the results. All raw traces retain their original coordinates, phase and heading.

**Reproduction.** The default checker uses the bundled data. The options below add blank replays, an independent forward simulation, a complete rescan of the pinned volunteer map and fresh replays of all 1,515 numbered cases. The last two commands can take appreciably longer.

~~~sh
python3 tools/verify_period564.py
c++ -O3 -std=c++17 tools/replay.cpp -o replay
cc -O3 -std=c11 tools/check_period564_forward.c -o forward564
c++ -O3 -std=c++17 tools/shape_replay.cpp -o numbered
python3 tools/verify_period564.py --replay ./replay --forward ./forward564
python3 tools/verify_period564.py --map 510M.csv.gz --numbered ./numbered
~~~

## Period 922

**Two literal proofs.** Start [the short rule](rules/08/LLLLRRLR.md) and [its double](rules/16/LLLLRRLRLLLLRRLR.md) at the origin facing north with every cell zero. The C++ checker verifies propagation on the translated forward rays at move 2,734,109,696. It then works backwards. The last failures of the position, pose and full-event comparisons are at moves 2,734,106,008, 2,734,106,009 and 2,734,106,017. At move 2,734,106,018 it checks propagation again and excludes proper divisors of 922 using the headings. Reducing the long counter modulo eight yields the short one on every visit, so the physical paths agree. Each spelling has its own trace.

**Independent walk.** A forward-only C simulation of the double records a 97 × 97 neighbourhood after 2,734,106,008 moves. A separate walk stays inside this crop for 3,690 further moves and reproduces both sets of clocks. Golly 5.0 matched the head and nonzero cells of the eight-letter rule at 100,000 moves from blank and at 2,734,109,698 from the [local seed](data/period-922/golly-seed.json). These are endpoint checks. The second applies only to that finite seed. Neither measures visited history.

The [certificate](data/period-922/certificate.json) includes the departure list and source references. Run the first command for the offline checks. The remaining commands add blank replays and the independent walk.

~~~sh
python3 tools/verify_departures.py --word LLLLRRLR
c++ -O3 -std=c++17 tools/replay.cpp -o replay
cc -O3 -std=c11 tools/check_eight_forward.c -o forward8
python3 tools/verify_departures.py --word LLLLRRLR --replay ./replay --forward ./forward8
~~~

## Finite seeds for the single-right family

The 12 December 2026 proof package *SingleRight-Lean* treats the rule with a single penultimate R and L elsewhere. In namespace `TurmiteLean.Highways.SingleRight`, `finite_seed` gives every length *n* ≥ 6 a finite seed with least period **56n − 52** and drift (2, 2). At even lengths `balanced_seed` gives a different seed with least period **28n − 26** and drift (1, 1).

Each block has 21 right turns. The three square counts (a, b, c) become (n − 2 − a, n − 4 − b, n − 6 − c) after one block. Two blocks restore the counts and contain 14n − 30 square circuits. A single block suffices exactly when the triples agree. At length 12 the blank trace alternates (0, 7, 5) and (10, 1, 1). Although both blocks take 310 moves, their orders differ. The blank period is 620. The balanced seed with (5, 4, 3) has period 310.

Theorems `from_blank` and `checked_blank` require evidence that the blank trajectory reaches the stated entrance. The ten illustrated blank proofs stand independently. An observed trace alone cannot verify the entire forward region. The seeded theorem gives no general blank-start onset bound.

**Proof provenance.** The supplied portable archive `SingleRight-Lean-20261212.zip` has SHA-256 `1a6552a415c9f505378f826f954238684186b4e0e2cf1a9e37b93cf8dcdfdab4`. On 12 December 2026 we rebuilt it with Lean 4.34.1, audited the declarations and reran kernel replay on all seven modules. The package’s `CheckAtlas.lean` matched all 5,920 departures and ten translated endpoints at lengths 7–16. Its local eight-letter crop passed after 297 moves and the obstructed control failed as expected. The portable project is separate from this atlas release. [Blank-start measurements](#one-right-turn-in-the-rule)

## Period 996

**Two literal proofs.** Start [the short rule](rules/08/LLLLRLRR.md) and [its double](rules/16/LLLLRLRRLLLLRLRR.md) at the origin facing north with every cell zero. The C++ checker verifies propagation on the translated forward rays at move 607,741,952. It then works backwards. The last failures of the position, pose and full-event comparisons are at moves 607,738,415, 607,738,416 and 607,738,675. At move 607,738,676 it checks propagation again and excludes proper divisors of 996 using the headings. Reducing the long counter modulo eight yields the short one on every visit, so the physical paths agree. Each spelling has its own trace.

**Independent walk.** A forward-only C simulation of the double records a 97 × 97 neighbourhood after 607,738,415 moves. A separate walk stays inside this crop for 3,986 further moves and reproduces both sets of clocks. Golly 5.0 matched the head and nonzero cells of the eight-letter rule at 100,000 moves from blank and at 607,742,401 from the [local seed](data/period-996/golly-seed.json). These are endpoint checks. The second applies only to that finite seed. Neither measures visited history.

The [certificate](data/period-996/certificate.json) includes the departure list and source references. Run the first command for the offline checks. The remaining commands add blank replays and the independent walk.

~~~sh
python3 tools/verify_departures.py --word LLLLRLRR
c++ -O3 -std=c++17 tools/replay.cpp -o replay
cc -O3 -std=c11 tools/check_eight_forward.c -o forward8
python3 tools/verify_departures.py --word LLLLRLRR --replay ./replay --forward ./forward8
~~~

**Comparisons.** The optional numbered walker reproduces the 41 numbered traces used in the [source review](SOURCES.md#period-996). The short-rule index builder checks that the main catalogue includes all 45 original primitive short cards and the two later eight-letter cards. The [follow-up sheet](data/sweep/) covers both of those additions and two more five-letter rules. It compares the period, drift and all three onset counts with the bundled Field Atlas table. For a departure-by-departure comparison against the [pinned Field Atlas checkout](https://github.com/lcww1/turmite-field-atlas/tree/418d722c3c4c8c0fc264b9e171241bf27ced81c0), pass its directory as shown below.

~~~sh
c++ -O3 -std=c++17 tools/shape_replay.cpp -o numbered
python3 tools/verify_departures.py --word LLLLRLRR --numbered ./numbered
python3 tools/build_short_highways.py --check --field /path/to/turmite-field-atlas
~~~

## Lengths 17 and 18

[Two blank starts and the balanced seed](https://lcww1.github.io/turmite-highway-atlas/single-right.html) · [Evidence](data/single-right/extended)

Run `python3 -B tools/verify_extensions.py` for the trace, clock, block, snapshot and balanced seed checks. Add `--blank` to compile the C++17 propagation checker and a separate C11 forward walk. The latter records every event around onset and the complete rectangular tape at a block boundary. It halts if the array guard is reached. The supplied ZIP files each contain `tape.bin`, one unsigned colour byte per cell, x fastest from west to east, rows south to north. The bounds in `frame.txt` are inclusive in the order minimum x, minimum y, maximum x, maximum y. The rectangle encloses all earlier departures. All other cells are blank.

The two forward-ray proofs start at 3,203,000,000 and 4,886,000,000 completed moves. Each replay reverses to the last failed comparison and recertifies at the full-event onset. All proper divisors fail on the heading cycle. Both snapshots use south-facing heads with local north pointing west. At length 17 the snapshot is at phase 488. At length 18 it is at phase zero. There, local (1, 0) reads 15 instead of 11. Substituting 11 passes the test as a control only. The original unaltered orbit skips this cell for all 446 moves to the next block, where the test succeeds without a substitution. Both drivers also reject a deliberately obstructed entrance.

With the separate [Lean project](#finite-seeds-for-the-single-right-family) built, unpack the appropriate snapshot and run `lake env lean --run /path/to/Check18.lean /path/to/tape.bin /path/to/trace.csv` from that project, substituting the length-17 driver and files for the other case. The drivers supply every nonzero cell to `checkEntry`. They check the complete period and endpoint from each accepted entrance. The Lean theorem covers propagation and leastness given its hypotheses. Connecting those states to blank relies on numerical replay of the prefixes. The Python checker independently verifies the 27-cell balanced seed by direct simulation and translated forward-ray equality. Its first block has a primitive heading cycle.

## Nine-letter reports

The [seven rows](data/nine/certificates.csv) preserve the literal rule, signed drift, three onset clocks, propagation witness clock, shape and traversal identifiers, physical data digests and prior report URL. The reports supply a candidate period and path onset. Starting from blank, the C++ checker advances to four periods after that candidate onset. It checks the translated forward rays, reverses to the last mismatch for each clock, verifies the rays again at full onset and tests the heading cycle against every proper divisor.

A separate C walk from blank recorded a window beginning 3,000 moves before each reported path onset and ending five periods after it, exclusive. Comparing events one period apart locates all three last failures within each window. All 2,100 full-onset events also agree with the C++ traces. The C walk checks the finite history. The propagation argument establishes the infinite continuation. The validated Golly bridge stops at eight letters.

Run `python3 -B tools/verify_nine.py` to check the retained evidence and the [proof sheet](https://lcww1.github.io/turmite-highway-atlas/nine.html). Add `--blank` to compile and run both C++17 and C11 replays. This requires about 321 billion physical moves in aggregate. The seven proofs enter the coverage ledger separately from the illustrated shape catalogue. If a rule later receives a full atlas plate, its replay reference remains and it still counts once.

## The 36-edge drawing

The 484-move nine-letter result is one of the [seven replays](#nine-letter-reports). We independently replayed the 488-move rule and volunteer 210,657,071 from blank using the two walkers. The [comparison record](data/period-484/comparison.json) contains the witness clocks, signed vectors, digests and source details. The physical CSVs start at the first full event. The nominal period of each passes the forward-ray and least-heading-period checks.

For display only, transform the nine-letter 484 path by (x, −y), the long volunteer path by (−y, x) and the 488 path by (−x, −y). Each then advances by (2, 2). Start the first two at zero-based full-event phases 183 and 221, translate each start to (0, 0) and continue across the original phase boundary using the measured drift. Keep time running forward.

For each directed step (x, y) → (u, v), the key (x mod 2, y − x, u − x, v − y) identifies its edge and direction modulo (2, 2). The two 484 walks have identical multiplicities on all 72 keys. Dropping x mod 2 counts modulo the shortest spatial repeat (1, 1). For the three-way comparison shift the lowest y − x to zero and count each horizontal and vertical edge between adjacent diagonal levels. All three cover 36 keys. The 488 walk gains 72 crossings and loses 68 relative to the first 484 walk under this alignment.

A shared run of k moves contains k − 1 internal turns. Across every cyclic offset and both choices of reflection, the longest common factor of the 484 turn sequences has 241 turns. The aligned paths realise 242 moves, attaining the bound. The cells agree through move 242, differ at move 243 and first meet again after the split at move 257.

Run `python3 -B tools/verify_drawing_484.py --blank` for the comparison, the retained nine-letter windows and both fresh shorter replays. Use `--all-blank` to include both long-prefix replays. Run `python3 -B tools/build_shape_index.py --check` to verify the display against the traces.

## Period 512

The literal replay for `LRLRLRRLR` certified the translated future rays at 45,836,871 moves. Reversing to each last failure gave the first repeating position at 45,835,335 and heading and full event at 45,835,336. The replay certified the rays again at full onset and checked every proper divisor of 512 against the heading cycle. The separate forward walk begins on blank and saves 2,050 events starting one move before path onset.

For an undirected edge take the western or southern endpoint (x, y). Its orientation, x modulo 2 and 3x − y identify the edge up to translation by (−2, −6). The only possible shorter lattice translation along this strip is (−1, −3), which flips x parity. Among 153 classes, 142 have a partner and 11 lack one. The verifier checks that result independently by explicit translation across the entire span of the measured period.

Run `python3 -B tools/verify_period512.py --blank` for the two literal walks, numbered replay, archived cycles and spatial test. Omit `--blank` for the saved evidence. [Physical trace](data/traces/LRLRLRRLR.csv) · [Source records](SOURCES.md#period-512)

## Ten-letter reports

The [14 certificates](data/ten/certificates.csv) cover all reports that lacked propagation proofs at length 10 in v1.15.0. Each C++ replay started with the literal L-first word and an empty tape. At the reported path onset plus four periods we verified closure of the pose and equality along every forward ray. Reversal found the last failed comparison for each clock. A second translation check at full onset and the failure of every proper divisor on the heading cycle establish propagation and leastness.

A C11 forward walk independently followed each blank trajectory. The saved windows run from 3,000 moves before the reported path onset through five periods after it, with the endpoint excluded. Both programs agree on the three clocks and all 6,972 departures. This involves about 449 billion moves in total across the two programs. The validated Golly bridge covers up to eight letters.

Run `python3 -B tools/verify_ten.py` to check the saved evidence, digests, coverage links, three published cycles and the generated proof sheet. Add `--blank` to repeat the walks and the volunteer replay. The columns `indexed_drawing` and `indexed_traversal` give representative matches to v1.15.0. The `nine_drawing` column compares the nine-letter proof sheet. A blank cell indicates no match in that comparison. The main shape index expands one drawing at a time, independently of the proof ledger.

## Lengths 19 and 20

The new blank runs use `L` repeated 17 or 18 times followed by `RL`. Start with the head at (0, 0) facing north on a zero tape. We sampled the proposed periods at million-move intervals, testing 534 before 1,068 at length 20. A scan of recurring headings and old colours also allowed other short cycles. A sample counted only after the forward-ray test. From blank we then independently replayed each witness, reversed to each last mismatch, recertified translation at full-event onset and excluded all shorter generators using the primitive heading cycle.

| Length | Path onset | Heading onset | Full event | Checked block entrance | Later propagation witness |
|---|---:|---:|---:|---:|---:|
| 19 | 8,675,426,395 | 8,675,426,396 | 8,675,426,676 | 8,675,427,014 | 8,676,000,000 |
| 20 | 3,328,319,263 | 3,328,319,264 | 3,328,319,603 | 3,328,319,612 | 3,329,000,000 |

A separate forward walk in C checked the onset windows and wrote the full tape at each first repeating full event, using the [same snapshot format](#lengths-17-and-18). Both complete snapshots and all 2,080 physical departures were reproduced on a second pair of runs. The [length-19 driver](data/single-right/extended/19/Check19.lean) advances the supplied tape by 338 moves. The [length-20 driver](data/single-right/extended/20/Check20.lean) advances it by nine. Each checks every step against the physical trace, supplies every nonzero cell to `checkEntry`, rejects a deliberately obstructed control and compares a full period plus its translated endpoint. The accepted heads face south with local north pointing west. The checks cover 3,821,439 and 1,980,816 nonzero cells respectively. The recorded entrances are sufficient witnesses. The earlier onset times come from the backwards comparisons.

At length 20, the square count per block is 77 + 2(a + b + c), with the sum ranging from 0 to 48. Each block takes 34 moves plus four moves per square. This gives 342 to 726 moves. The blank entrance alternates (18, 15, 14) and (0, 1, 0), giving 718 and 350. The balanced triple (9, 8, 7) produces 534 twice. The [27-cell seed](data/single-right/extended/balanced20/seed.csv) starts at the origin facing west. A separate Python replay verifies its forward rays and leastness, including the single-cell drift in both axes.

Run `python3 -B tools/verify_extensions.py` for the physical traces, snapshots, support checks and both finite seeds. To replay the two new blank prefixes as well, use `python3 -B tools/verify_extensions.py --blank --length 19 --length 20`. Run `python3 -B tools/build_shape_index.py --check` to reproduce the supplement and the length selector. To check the Lean drivers, use the [separate portable project](#finite-seeds-for-the-single-right-family) and the archive instructions for lengths 17 and 18, substituting the appropriate length and files. The [balanced driver](data/single-right/extended/balanced20/Balanced20.lean) takes no arguments. All seven SingleRight modules passed kernel replay again on 13 December 2026. The proof project is a separate dependency. The public Python, C and C++ checks work without it.

The blank prefixes are computational. The formal theorem supplies propagation and leastness once its entrance conditions hold. The [later blank-start results](#single-right-classification-from-blank) identify exceptions.

## Eleven-letter reports

The last four reports through length twelve came from numbered volunteer assignments. The search began with the archived period, unsigned drift magnitudes and signed winding for the numbered spelling. Each numbered run found a clock where the pose closes under translation and every forward ray resets. For numbers 1,151, 1,711 and 1,979 we exchanged L and R and reflected x to obtain the L-first prediction. Number 1,368 already uses the L-first word. No cyclic rotation of a rule is allowed.

Each literal replay began again from blank. At the certified clock the C++ checker verified forward rays, reversed to each last failed onset comparison and certified the rays at full onset. Every proper divisor failed on the heading cycle. The recorded phase of the numbered turn cycle is the difference between the certificate clock and full onset modulo the period. A separate C walk recorded the events from one move before path onset through the end of four full periods. It reproduced all clocks and all 1,512 departures. The validated Golly bridge supports words through eight letters.

Run `python3 -B tools/verify_eleven.py` to check the [saved evidence](data/eleven), drawings and coverage through length twelve. With `--blank` the checker recompiles the numbered C++ probe, literal C++ checker and separate C walk and repeats all twelve runs. The [proof sheet](https://lcww1.github.io/turmite-highway-atlas/eleven.html) separates the recorded onsets from the later witness clocks.

## Period 1772

The new plate uses the [ten-letter replay](data/ten/LLLLLRLRRL/trace.csv) published in v1.16.0. Repeating both blank runs reproduced the physical trace at full onset and its entire [onset window](data/ten/LLLLLRLRRL/window.csv). The ant moves six cells west and six north per 1,772 moves. For comparison only we map (x, y) to (−x, y), giving (+6, +6). We retain the [earlier comparison axes](#the-36-edge-drawing) for the two nine-letter walks. Their drift is (+2, +2) in these coordinates.

To compare equal advances, take three periods of each shorter walk. Assign each edge between adjacent diagonals to the smaller endpoint value of y − x, indexing the first gap as 1. For each walk the horizontal and vertical counts within each of the 18 gaps are equal. With one 1,772-move period the excess over 3 × 484 is 416 additional crossings less 96 fewer crossings, giving 320. The excess over 3 × 488 is 428 less 120, giving 308. These counts use the displayed alignment. The three total distances and durations are independent of alignment.

The verifier also tests the repeating sets with an independent translation-cell comparison. After all symmetries and translations, volunteer 363,340,096 shares the drawing of `LLLRL`, not the drawing of `LLLLLRLRRL`. The stored traces retain literal coordinates throughout. Run `python3 -B tools/verify_1772.py --blank` to replay both rules using both walkers, check the source evidence and verify the crossing counts. Omit `--blank` to use the archived traces.

## Lengths 21 and 22

Start on blank facing north. At million-move intervals we tested 1,124 moves at length 21, and 590 and 1,180 at length 22, checking the shorter candidate first. We also searched the last 12,288 heading and read pairs of each interval for other cycles short enough to repeat three times. A sample only qualified if its translated future rays reset. We then replayed each literal rule independently to the witness clock, reversed to each last mismatch, recertified translation at the full event and ruled out every proper divisor of the heading period.

| Length | Path onset | Heading onset | Full event | Checked entrance | Propagation witness | Drift |
|---|---:|---:|---:|---:|---:|---|
| 21 | 17,402,258 | 17,402,259 | 17,402,319 | 17,402,677 | 18,000,000 | (+2, +2) |
| 22 | 10,345,804,166 | 10,345,804,167 | 10,345,804,703 | 10,345,805,061 | 10,346,000,000 | (−2, −2) |

A separate C walk captured each onset window and complete rectangular tape at full-event onset, in the [snapshot format](#lengths-17-and-18). Both walks agree on all 2,304 departures and the three onset clocks. Both accepted entrances happen to be 358 moves after full onset. This identifies sufficient witnesses only.

**Length 21.** The [physical trace](data/single-right/extended/21/trace.csv) starts with a 358-move block. Local north points north. The first template differs from the full-event snapshot at exactly (31, 107) and (34, 107). The recorded colours are 16 and 17, with template values 14 and 18 respectively. The [Lean driver](data/single-right/extended/21/Check21.lean) tests those two substitutions as a control only. The untouched run visits neither cell during that block. At (31, 108), facing west, the next entrance passes on the original orbit with all 45,298 nonzero cells accounted for.

A block takes 16n + 22 + 8(a + b + c) moves. The two triples (0, 0, 0) and (19, 17, 15) give the shortest and longest possible blocks at that length, 358 and 766. The table on the supplement starts with the checked entrance and therefore lists 766 first.

**Length 22.** The [driver](data/single-right/extended/22/Check22.lean) accepts the entrance at (−183, −1,308) facing east, with local north pointing south and a support of 3,935,847 nonzero cells. The [blank trajectory](data/single-right/extended/22/trace.csv) alternates (20, 18, 4) and (0, 0, 12), taking 710 and 470 moves. The [balanced seed](data/single-right/extended/balanced22/seed.csv) starts facing west at the origin with every unlisted cell blank. Its triple (10, 9, 8) is unchanged after one block. A direct check verifies perpetual translation by (+1, +1) and least period 590.

**Reproduction.** Run `python3 -B tools/verify_extensions.py` to check the retained tapes, trajectories, block counts and balanced seeds. Add `--blank --length 21 --length 22` for both literal blank walks at both lengths and the numbered length-21 replay. The Python entrance check uses the actual frame at each entrance. The family display and all sixteen length controls are built by `python3 -B tools/build_shape_index.py`.

For the separate [Lean project](#finite-seeds-for-the-single-right-family), follow the [snapshot instructions](#lengths-17-and-18) with the appropriate length. The [balanced driver](data/single-right/extended/balanced22/Balanced22.lean) takes no arguments. All seven modules passed kernel replay again. Both blank drivers rejected an obstructed entrance, checked the actual supported tape and matched the complete subsequent period and endpoint. The finite blank prefixes rely on computational replay. See the [later blank-start classification](#single-right-classification-from-blank).

## Thirteen-letter pilot and follow-up

The starting population is the 303 length-13 rows marked report at commit f3654e0. Sort by increasing period, then volunteer number. Take the first two, the last two axial cases, the last strictly oblique case and the last case overall. Remove those six and take zero-based ranks floor((2j+1) × 297 / 36) for j = 0 through 17. These 24 include 76,102 departures. The pilot measures the feasibility of the procedure. Its deliberately extreme cases make it unsuitable for estimating a population mean.

The three serial commands totalled 2.458 seconds in the pilot and 37.821 seconds in the follow-up, measured by the monotonic wall clock around each subprocess. These single-run observations include process startup and exclude compilation, packaging and Python checks. The rule rows preserve the three separate timings.

Run `python3 tools/verify_thirteen.py --pilot` for fresh pilot trajectories or use `--blank` for all 303. Without flags the checker validates the archived observations and the generated page. Use `--write` to regenerate it. Each rule directory inside [the ZIP](data/thirteen/evidence.zip) holds the numbered turn sequence, one literal period at full onset and the independent forward window from one step before path onset up to, but excluding, full onset plus four periods.

The numbered replay seeks a translating witness with the reported drift magnitudes, winding and period, up to a 500-million-move search limit. Complementing the letters reflects the east coordinate and the turn sense. The literal replay checks forward rays, walks back to each last mismatch and verifies propagation again at full onset. The independent C walk checks the three thresholds without bounding the lag by the period. Cyclic alignment uses the actual difference of the witness and full clocks. The path viewer reconstructs moves from successive incoming headings. The shape and traversal totals use the same equivalences as the [drawing index](SHAPES.md).

## The 32-edge drawing

Run `python3 tools/verify_620.py --blank` to recompute all three literal periods and the independent onset windows. The checker also matches every turn-derived edge set against McNamara’s earlier cycle on a common translation strip. The shortest spatial translation is (1,1) up to symmetry. Each period covers two repeats and has its own traversal hash.

For the comparison only, change the signs of negative drift axes. With the drift now (2,2), classify each step by the smaller of the two endpoint values of north minus east. Subtract the minimum and add one. This gives 16 gaps with equal horizontal and vertical crossing counts within each. The counts retain all repeated visits. Each row of bars sums across gaps to its physical period.

## Lengths 23 and 24

Start at the origin facing north on a blank grid. At million-move boundaries we tested period 1,236 at length 23 and periods 646 and 1,292 at length 24, shortest first. The last 12,288 heading and colour pairs at each boundary also supplied any shorter candidate repeating at least three times. Only a closed period with a nonzero displacement and a reset along every future ray qualified.

| Length | Path onset | Heading onset | Full event | Checked entrance | Propagation witness | Drift |
|---|---:|---:|---:|---:|---:|---|
| 23 | 21,742,120,030 | 21,742,120,031 | 21,742,120,669 | 21,742,120,711 | 21,743,000,000 | (+2, +2) |
| 24 | 2,722,617,974 | 2,722,617,975 | 2,722,618,673 | 2,722,618,675 | 2,723,000,000 | (-2, -2) |

The C++ replay backs up from the witness to the last mismatch for each clock, certifies the full onset and tests every proper divisor against the headings. A separate C walk starts from blank, records the window from one step before path onset to four periods past full onset (exclusive), and saves the complete rectangular tape at full onset. The frame specifies its bounds. Every cell outside is zero.

Run `python3 tools/verify_extensions.py --blank --length 23 --length 24` to reproduce both walks and compare the bytes. Without flags the checker validates the saved data, including all four balanced seeds, reconstructed turn blocks and the entrance conditions on the full tapes.

The [length-23](data/single-right/extended/23/Check23.lean) and [length-24](data/single-right/extended/24/Check24.lean) drivers use the same SingleRight project as the earlier checks. Unpack the snapshot for each length and pass its tape.bin and trace.csv to `lake env lean --run` after the corresponding driver filename. Each driver advances from full onset to the stated phase, checks the complete nonzero support, rejects an obstructed control, then compares one full period and the translated endpoint. The private project was rebuilt and its seven modules kernel replayed. The executable checks take the computed snapshots as inputs. The long blank prefixes remain computational evidence.

At length 23 the successive triples are (4, 18, 13) and (17, 1, 4). At length 24 they are (0, 20, 3) and (22, 0, 15). The first 590 moves contain a run of 89 left turns. In the balanced length-22 seed the longest run is 81, so these equal durations represent different orders. Both blocks begin with a right turn, so no run of left turns straddles the boundary. For the [balanced seed](data/single-right/extended/balanced24/seed.csv) the triple (11, 10, 9) stays fixed. The 646 departures start at (0, 0) facing west and translate by (+1, +1). [Lean driver](data/single-right/extended/balanced24/Balanced24.lean)

## Fourteen-letter pilot

Start with all 619 length-14 rows marked report at [v1.23.0](https://github.com/lcww1/turmite-highway-atlas/blob/v1.23.0/data/coverage/rules.csv). A zero minor drift is axial. Equal positive magnitudes are diagonal. Other positive pairs are oblique. Split each group again by whether the volunteer word spells the L-first rule or its complement. Sort by period and then by volunteer number. From a group of size N select zero-based ranks floor(i × (N − 1) / 5) for i from 0 through 5.

| Drift | Literal | Mirror | Pilot | Follow-up |
|---|---:|---:|---:|---:|
| Axial | 8 | 13 | 12 | 9 |
| Diagonal | 255 | 304 | 12 | 547 |
| Oblique | 18 | 21 | 12 | 27 |

The procedure intentionally overrepresents rare drifts. It tests feasibility and edge cases. The 36 pilot cases took 6.965 seconds across the three serial commands. The other 583 took 87.066 seconds. These are summed subprocess wall times, including startup and excluding compilation, analysis and packaging. They are observations from one run.

The [three checks](#thirteen-letter-pilot-and-follow-up) apply unchanged. From blank, recover the numbered witness and winding, independently prove propagation for the exact literal rule, and check every event near onset with a separate forward C walk. Never cap the colour lag at one period. The longest lag relative to period in this batch is 1,083 / 484. It occurred outside the pilot.

Run `python3 tools/verify_fourteen.py --pilot` to repeat the pilot or `python3 tools/verify_fourteen.py --blank` for all 619. Without flags the checker validates the stored evidence, stratification, clocks, hashes, page and coverage totals. With `--write` it rebuilds the page. The [ZIP](data/fourteen/evidence.zip) has a directory per word with the replayed numbered turns, physical period and onset window. In [the table](data/fourteen/certificates.csv), group gives the batch and stratum gives the drift and spelling.

## The 72 thirteen-letter drawings

Subtract the 74 v1.24.0 drawing identifiers from the 98 distinct drawings in [the thirteen-letter replays](data/thirteen/certificates.csv). The intersection contains 26 drawings. Include every thirteen-letter replay on each remaining drawing, retaining the original signed coordinates, phase and all three clocks. This adds 109 rule cards and 117,174 physical departures. Their proofs were already counted, so the survey total is unchanged.

The [comparison records](data/expansion-13/witnesses.csv) use one row per distinct matching turn string within each source file. For a candidate drift (x, y), divide both components by their greatest common divisor. Compare absolute sorted components and transverse span first. The span is the range of the determinant of that primitive vector and the visited positions. Both tests are invariant under translation and lattice symmetry. For surviving pairs compare canonical edge sets, then primitive turn cycles up to cyclic phase and reflection.

Run `python3 tools/verify_expansion13.py` to compare every new plate trace with the original ZIP, reconstruct the witnesses and independently check edges in a common translation cell. Pass `--seeds PATH` to compare the preserved cycles with the pinned McNamara TSV. The checker also verifies 107 matching fourteen-letter walks on 32 drawings. Forty have an order already represented on the corresponding thirteen-letter page. The others use a different order. The supplementary matches do not enter the illustrated rule totals.

## Lengths 25 and 26

The [lengths 23 and 24 procedure](#lengths-23-and-24) was repeated with periods 1,348 at length 25 and 702 and 1,404 at length 26, checking the shorter candidate first. Both words start on the blank lattice facing north.

| Length | Path onset | Heading onset | Full event | Checked entrance | Propagation witness | Drift |
|---|---:|---:|---:|---:|---:|---|
| 25 | 9,982,406,879 | 9,982,406,880 | 9,982,407,732 | 9,982,407,734 | 9,983,000,000 | (+2, −2) |
| 26 | 3,907,175,078 | 3,907,175,079 | 3,907,175,891 | 3,907,175,892 | 3,908,000,000 | (−2, +2) |

Run `python3 tools/verify_extensions.py --blank --length 25 --length 26` for fresh C++ propagation checks and independent C onset windows and snapshots. Without flags this also checks the archived periods, blocks, complete entrance regions, seed trajectories and translated rays. The C++ checker verifies leastness against every proper divisor.

For the two new cases, the triples at the checked entrances are (0, 0, n − 7), then (n − 2, n − 4, 1). Substitution into the block time 16n + 22 + 8(a + b + c) gives 24n − 34 followed by 32n − 18 moves. The two examples share this split. No assumption about the splits of other blank starts is needed.

The [length-25 driver](data/single-right/extended/25/Check25.lean) advances the full-onset snapshot by two moves to (1,165, −221) facing north, with 3,621,214 nonzero cells. The [length-26 driver](data/single-right/extended/26/Check26.lean) advances one move to (196, 840) facing south, with 1,777,422 nonzero cells. Each accepted the entrance, rejected a deliberately obstructed control and matched every departure and the translated endpoint. The seven SingleRight modules passed kernel replay again. The Lean drivers require the same separate SingleRight project as the preceding checks. These computations link the recorded entrances to the conditional theorem. The long blank prefixes remain computational results.

The [balanced 26-letter driver](data/single-right/extended/balanced26/Balanced26.lean) constructs the fixed triple (12, 11, 10) and its 27-cell seed. The head starts at the origin facing west and advances (+1, +1) every 702 moves. Independent replay checks propagation and leastness.

The [590-move comparison](https://lcww1.github.io/turmite-highway-atlas/single-right.html#three-590) starts each blank block at the checked entrance and the balanced 22-letter walk at its seed. Each begins with a right turn. Counting left turns after each of the 21 right turns gives maxima of 81, 89 and 97 respectively. The checker also compares the three canonical turn strings.

## Fifteen-letter pilot

Use the [1,174 pending rows](https://github.com/lcww1/turmite-highway-atlas/blob/2cf2e1acbbbff5f9fccba7193a0b6e4b53777a1d/data/coverage/rules.csv) with length 15. Follow the [six-stratum selection](#fourteen-letter-pilot) using period, then volunteer number. Select ranks floor(i × (N − 1) / 5) for i = 0 through 5 in each group.

| Drift | Literal | Mirror | Pilot | Follow-up |
|---|---:|---:|---:|---:|
| Axial | 17 | 24 | 12 | 29 |
| Diagonal | 461 | 589 | 12 | 1,038 |
| Oblique | 43 | 40 | 12 | 71 |

Run `python3 tools/verify_fifteen.py --pilot` for fresh walks on those 36 rules or `python3 tools/verify_fifteen.py --blank` for all 1,174. Without flags the checker checks the archive, source identities, distribution, clock records and viewer. The compact cases also require fresh mode to repeat the full dynamical and geometric calculations. Use `--write` to rebuild the page. Timings sum the three subprocesses, including startup, excluding compilation and geometry. The pilot took 13.56 seconds and the follow-up 174.86 seconds. These are individual observations on one machine.

The ordinary trace format applies to 1,172 rules. The literal walker now accepts up to 100,000 moves per cycle, including the 66,742-move oblique case. The other two rules have compact lossless records in the same [evidence ZIP](data/fifteen/evidence.zip).

### Reading a long trace

For each long rule, meta.txt contains the word, period, signed east and north drift, path, pose and full onsets, witness clock, the head pose one move before path onset, the head pose at full onset, and signed winding. A pose gives x, y and incoming heading, numbered 0 through 3 clockwise from north. The matching numbered word has its own mirror.txt. The two words have identical colour reads and reflected east coordinates.

Each successive byte in reads.bin is the colour read at a departure, from path onset minus one up to, but excluding, full onset plus one period. The last period is the physical trace. Its raw bytes define trace_sha256, and the whole read stream defines window_sha256. To expand one period to CSV, extract the ZIP, then run these commands from the repository root, substituting the extracted rule directory.

```sh
c++ -O3 -std=c++17 tools/long_geometry.cpp -o long_geometry
./long_geometry /path/to/LLRLRRLRRRLLLLL --csv > period.csv
```

### Long-period verification

The C++ program independently replays the literal and numbered words. It keeps two tapes, at twice and three times the period. For every site used during the period it compares colours along the entire forward displacement ray on the first tape against the translated ray on the second. All moves are guarded. Outside the allocation both tapes are blank and a departing ray cannot re-enter the rectangle. The program reverses both walks to the last disagreement of each kind, repeats the ray test at full onset and excludes each possible shorter generator by testing the period divided by every distinct prime factor.

The independent C walk reads the literal rule from blank, checks the saved bytes and starts a second head at the saved pose one move before path onset. The earlier head follows the read stream one period behind. Comparison at each step through full onset plus two periods checks all three last disagreements, the winding and the endpoint.

Long geometry uses the diagonal case of the standard edge quotient. After orienting the drift northeast, use y − x and y modulo the diagonal displacement. Test all divisors for the shortest translation. For each symmetry retain the shifts tied for the least prefix of the sorted edge list, one transverse row at a time. The result is the same lexicographic minimum as exhaustive shift enumeration. The enlarged maps retain each edge at two pixels per lattice cell. The previews downsample these maps. A gap in the [crossing counts](data/fifteen/crossings.csv) lies between adjacent values of y − x for equal drift components or y + x for opposite components. Each departure crosses one gap. Each count is even because the transverse coordinate returns to its starting value.

## The 111 fourteen-letter drawings

The v1.27.0 shape index represented 66 of the 177 drawings in [the fourteen-letter proof sheet](data/fourteen/certificates.csv). We took every rule on the other 111 drawings and retained the exact orientation and phase of all 153,908 departures. These 132 rules already counted towards the overall proof total.

Run `python3 tools/verify_expansion14.py` for the plate, geometry and comparison checks. The checker uses the [same independent common-strip test](#the-72-thirteen-letter-drawings) and accepts the same optional `--seeds` TSV. It checks the separate nine- and ten-letter matches against their saved physical traces. Of 81 linked length-fifteen rules on 44 of the drawings, 42 follow a represented order and 39 follow different orders. These links leave the illustrated membership counts unchanged.

## Single-right classification from blank

The rule is L repeated n−2 times, then RL. The local atlas compares the 22 consecutive blank trajectories of lengths 7–28 and separately checks length 236. The [TurmiteLean research branch](https://github.com/lcww1/turmite-lean/pull/1) goes further. Its [theorems, axiom audit and remaining list](https://github.com/lcww1/turmite-lean/blob/fb5c575b6fb1be60aa7c7bc6759cefde8232d826/docs/single_right_finite.md) prove the least period 80n − 68 from blank at 65, 143 and 283 and the ordinary period 56n − 52 at 72 other lengths below 690 and every length from 690 onwards. The 14 December proof snapshot reduces exhaustiveness to 608 outstanding lengths, 51 of them below 65. A computational entrance and a full proof from the initial blank state have different verification requirements. The [two subsequent proof batches](https://github.com/lcww1/turmite-lean/tree/311e11f12348f532ba13474dce2472d72ba96df5/studies/short-sweep/classification) left 574 lengths, including 34 below 65. [Lengths 41, 45 and 9](https://github.com/lcww1/turmite-lean/tree/c4ed13bae311e7c92715c306a3c8eda235ba4492/studies/short-sweep/advance) reduced this to 571 and 31 respectively. The [next five proofs](https://github.com/lcww1/turmite-lean/tree/b540e60e23b4f4d7cb036508c5cb5b643829d8e8/studies/short-sweep/decisions/single) reduced the counts to 566 and 26. [Seven more proofs](https://github.com/lcww1/turmite-lean/tree/df242e39acfbe490ee79e30c073f7218f9e60a95/studies/single-right-seven) left 559 and 19. [Length 39](https://github.com/lcww1/turmite-lean/tree/c5168c6bf22141493dc2348265ffd9e221f6725f/studies/single-right-39) reduces the counts to 558 and 18. These formal obligations can include lengths with atlas checks.

## Site navigation and example

From the repository root use Python 3.11 or newer. Run `python3 tools/build_example.py --check` to verify the illustrated LR walk against the stored trace. Run `python3 tools/check_navigation.py` to check internal links, section targets, static navigation and headline counts. For shared navigation changes, update `tools/atlas_navigation.py`, run it to refresh the hand-written pages and rebuild the drawing, coverage, short-rule and replay sheets using their existing generators. The landing example uses an SVG path from 9,976 moves on blank cells followed by copies of the verified 104-move path. The slider changes only how many copies are highlighted.

## Lengths 27 and 28

We repeated the [single-right procedure](#lengths-23-and-24) from blank facing north with candidate periods 1,460 for length 27, then 758 and 1,516 for length 28. The blank length-28 cycle requires both blocks.

| Length | Path onset | Heading onset | Full event | Checked entrance | Propagation witness | Drift |
|---|---:|---:|---:|---:|---:|---|
| 27 | 133,115,655 | 133,115,656 | 133,116,426 | 133,116,428 | 134,000,000 | (−2, +2) |
| 28 | 5,518,394,531 | 5,518,394,532 | 5,518,395,026 | 5,518,395,212 | 5,519,000,000 | (−2, +2) |

Use `python3 tools/verify_extensions.py --blank --length 27 --length 28` for the two C++ forward-ray proofs and independent C replays. The checks compare the exact clocks, literal traces, onset windows and full tape snapshots and test every proper period divisor. Without flags the checker verifies the archived observations and six finite seeds.

The [length-27 driver](data/single-right/extended/27/Check27.lean) advances two moves from the snapshot to (−214, −186) facing south, with 165,077 nonzero cells. The [length-28 driver](data/single-right/extended/28/Check28.lean) advances 186 moves to (572, 742) facing south, with 2,253,086 nonzero cells. The seven SingleRight modules passed kernel replay. Both drivers accepted the complete computed support and rejected obstructed controls. They checked all 2,976 departures and the translated endpoints. These executable checks require the separate SingleRight project. The long prefixes from blank remain computational results.

The [balanced driver](data/single-right/extended/balanced28/Balanced28.lean) uses fixed counts (13, 12, 11). Its [27-cell seed](data/single-right/extended/balanced28/seed.csv) starts at the origin facing west and advances (+1, +1) every 758 moves. The independent replay verifies the heading period and all translated future rays.

### Testing both block starts

Run `python3 tools/verify_splits.py` to check [the 44 starts](data/single-right/extended/splits.csv) or use `--write` to regenerate them. Each block starts on a right turn. At every one of the 42 candidate phases we count subsequent left turns after each right turn. Runs after right turns 6, 19 and 21 encode four times the three adjustable counts. Test the bounds, form the complement and require that both generated blocks reproduce the entire cyclic word. Exactly two phases qualify per blank period. Each leads to the other at the measured block duration.

At lengths 8, 10, 21, 22, 25 and 26, a block begins with a = b = 0. Only 25 and 26 also have c = n − 7. The 27-letter walk uses (2, 23, 4) and (23, 0, 17), taking 686 and 774 moves. The 28-letter walk uses (24, 23, 0) and (2, 1, 22), taking 846 and 670 moves. This test concerns the 22 measured blank trajectories. It does not constrain other seeds or later lengths.

### The wider split search and length 236

Run `python3 tools/verify_splits.py --blank` for a fresh length-236 check. The [copied entrance table](data/single-right/extended/entrances.csv) matches [the TurmiteLean source](https://github.com/lcww1/turmite-lean/blob/680978aa1eb5c1302b06b6823dc2336b4a92fb29/docs/single_right_blank_data/entrances.csv) byte for byte. The checker tests every row from 7 through 689. It separates the three 29-right-turn exceptions and reads both triples in each of the other 680 rows. Eighty lengths admit a block with first two counts zero. Only 25, 26 and 236 also have the proposed third count. The [published tail construction](https://github.com/lcww1/turmite-lean/blob/199f05bdafdbfa1d394fc09fb5afe79b355bbbcd/docs/single_right_blank.md#690-and-above) uses (2, 0, n − 6) and (n − 4, n − 4, 0), so neither of its two displayed blocks has the target split for n ≥ 690. This is a comparison of the recorded entrances, with an independent replay at 236. It does not certify all 683 prefixes afresh.

At each of the 23 locally traced lengths the script divides the difference between the recorded entrance time and full onset by the least period. The quotient gives the number of translations and the remainder gives the phase. It checks the exact published position and heading and reconstructs both blocks in the recorded order. This also detects a swapped block pair, even when the periods agree.

At length 236 the [earlier witness](https://github.com/lcww1/turmite-lean/blob/680978aa1eb5c1302b06b6823dc2336b4a92fb29/docs/single_right_blank_data/entrances.csv#L231) is at step 8,718,814,975. The ray replay and independent forward walk give the following clocks.

| Path | Heading | Full event | Checked entrance | Least period | Drift |
|---:|---:|---:|---:|---:|---|
| 8,718,569,572 | 8,718,569,573 | 8,718,578,021 | 8,718,578,023 | 13,164 | (−2, −2) |

The [driver](data/single-right/extended/236/Check236.lean) reaches (−352, −425) facing east with 725,364 nonzero cells. It accepts the entrance, rejects the obstructed control and checks the 13,164 physical departures plus translated endpoint. The two blocks contain 5,630 and 7,534 moves. The earlier witness is exactly 18 periods after this checked entrance. The three independent replay cases at 27, 28 and 236 use the separate SingleRight project for the executable Lean checks. The Atlas makes no claim to have kernel-replayed the later classification branch.

## Sixteen-letter pilot

Start with the [2,219 report rows in v1.29.0](https://github.com/lcww1/turmite-highway-atlas/blob/v1.29.0/data/coverage/rules.csv). Split by drift and whole-word reflection. Within each group sort by increasing period, breaking ties by volunteer number. Sample zero-based ranks floor(i × (N − 1) / 5) for i = 0 to 5.

| Drift | Literal | Mirror | Pilot | Follow-up |
|---|---:|---:|---:|---:|
| Axial | 34 | 42 | 12 | 64 |
| Diagonal | 907 | 1,096 | 12 | 1,991 |
| Oblique | 69 | 71 | 12 | 128 |

Run `python3 tools/verify_sixteen.py` for the archived evidence and page, adding `--pilot` for 36 fresh runs or `--blank` for all 2,219. The latter repeats the numbered proof, literal proof with onset recovery and independent forward check. Use `--write` to refresh the page. The timings in the [certificates](data/sixteen/certificates.csv) are elapsed seconds per subprocess on one machine. Concurrent runs overlap.

For 2,218 rules the archive contains numbered turns, physical CSV and an independent onset window. For [volunteer 64587](https://lcww1.github.io/turmite-highway-atlas/sixteen.html#LLRLRRLRRRLLLLLL) use the [compact format](#reading-a-long-trace). The propagation witness at 38 periods (67,257,264 moves) falls after the long transient. The checker runs both spellings, compares the reflected poses and bytes, recovers the earliest three clocks, then checks the literal trace and crossing profile with the forward-only C walker. Only the last 1,769,928 bytes form the full cycle. There are 494 diagonal gaps. Their crossing counts sum to one period.

## The 154 fifteen-letter drawings

Group the fifteen-letter sheet by the canonical edge identifier. Remove every group already illustrated in v1.30.0. The [174 remaining records](data/expansion-15/members.csv) account for 36,041,422 departures. Compare each drawing with the earlier cycles described in [Sources](SOURCES.md#the-154-fifteen-letter-drawings), then join all sixteen-letter reports on the full drawing identifier. Test traversal equality separately. Exact search in the drawing index also accepts these linked words and periods.

Run `python3 tools/verify_expansion15.py` for the membership, witness and comparison checks. Pass `--seeds PATH` to compare the pinned TSV at the cited lines. Run both `python3 tools/verify_fifteen.py --blank` and `python3 tools/verify_sixteen.py --blank` to repeat the dynamical checks and recompute all three compact geometries. Use `python3 tools/build_shape_index.py --check` to compare the generated pages.

The two long fifteen-letter periods and the 1,769,928-move companion use the [compact period format](#reading-a-long-trace) in the corresponding evidence ZIP. For these plates, `tools/render.py` compiles the C++ geometry reader and checks the raster hash. It projects occupied vertices and edge midpoints at their physical coordinates, translates the mask for each successive cycle and marks both endpoints. The linked full-resolution views retain the fine structure.

## Three single-right exceptions

The comparison covers the words with one R in the penultimate position, one ant at (0,0) facing north and all cells initially zero. All clocks measure completed physical moves. Use Python 3 with assertions enabled.

```sh
python3 tools/verify_exceptions.py
python3 tools/verify_exceptions.py --blank
python3 tools/build_shape_index.py --check
```

The first command checks the hashes of the pinned inputs, both block constructions, signed drift and edge identities for the [683 recorded splits](data/single-right/exceptions/classification.csv). The [608 outstanding rows](data/single-right/exceptions/outstanding.csv) agree with the entrance survey on length, period, physical time and completed right turns. The complement gives the scope of that earlier result. The checker now compares the two later batches against this baseline by length, rights, physical clock and period, checks their six overlaps and reproduces the [574 earlier rows](data/single-right/exceptions/pending-574.csv). Removing 9, 41 and 45 gives [571 rows](data/single-right/exceptions/pending-571.csv), including [31 below 65](data/single-right/exceptions/pending-low-31.csv). Removing 61, 38, 55, 48 and 42 must reproduce the [566 rows](data/single-right/exceptions/pending-566.csv), including [26 below 65](data/single-right/exceptions/pending-low-26.csv). Removing 20, 24, 26, 31, 43, 51 and 52 must reproduce [559 rows](data/single-right/exceptions/pending-559.csv) exactly, including [19 below 65](data/single-right/exceptions/pending-low-19.csv). Removing 39 from those lists gives the [current 558 rows](data/single-right/exceptions/pending.csv) and [18 below 65](data/single-right/exceptions/pending-low.csv). The lookup above length 689 uses the published affine clock 47,448,890,655 + 68,768,320(<i>n</i> − 690) and the two splits (2, 0, <i>n</i> − 6) and (<i>n</i> − 4, <i>n</i> − 4, 0).

For the geometry check only, successive complete left-turn circuits on one square reduce to a single circuit. The reduction preserves every undirected edge and the outgoing pose. It leaves 680 ordinary splits with the 20-edge footprint and three with the 24-edge footprint. At the three exceptions the checker also compares each unshortened physical cycle with the period-332 trace for `LLLRL` in a shared translation cell. It checks exact traversal order, starting pose and clock at the survey’s recorded entrance using the phase relative to full onset.

The second command needs a C11 compiler and a C++17 compiler. It performs two full simulations of each exceptional orbit. They cover over 65 billion moves per implementation. Use the wide tape build for length 283. Both programs accept `-DWIDE_TAPE` for 16-bit cell colours, while their ordinary builds retain one byte per cell. The C++ replay checks equality on all translated forward rays at the supplied witness, moves backwards to the last mismatch for each clock, certifies again at full onset and rules out all proper divisors of the heading cycle. The independent C walk writes the interval from one move before path onset through four periods after full onset, with the final endpoint excluded. Its [windows and traces](data/single-right/exceptions) must match byte for byte. Neither walk skips any moves.

Use `python3 tools/verify_exceptions.py --write` to regenerate the two derived CSVs and `python3 tools/build_shape_index.py` to regenerate the study. Each plate uses `render_trace` in [tools/render.py](tools/render.py) on the physical trace beginning at full onset. The three extra lengths lie outside the short-rule totals. The atlas checks the physical records and their relation to the formal results. It does not repeat the Lean kernel build.

## The 224 sixteen-letter drawings

Subtract the drawings in the [v1.32.0 catalogue](https://github.com/lcww1/turmite-highway-atlas/blob/v1.32.0/data/shapes.csv) from the sixteen-letter sheet. Retain every rule on each missing drawing. This gives 249 traces, 452,624 physical departures and 247 traversal orders. Each period CSV must match its original ZIP entry byte for byte. The two components of the signed drift remain in east and north coordinates.

For comparison with earlier walks, filter candidates by primitive drift direction up to symmetry and the transverse span of their vertices. Compare complete canonical edge sets and check the common translation cell independently. Compare cyclic order using the separate traversal key. The search includes the [earlier cycles](SOURCES.md#the-224-sixteen-letter-drawings) and all shorter report sheets. Only the first occurrence of an identical turn word in each comparison file is needed.

Run `python3 tools/verify_expansion16.py` and optionally pass `--seeds PATH` for an exact comparison with the pinned TSV. Run `python3 tools/verify_sixteen.py --blank` for the full blank-start replay and `python3 tools/build_shape_index.py --check` for the index and pages. Each of the 434 drawings can be opened on the proof sheet with the filter set to the same drawing. A proof-sheet link does not add a second illustrated membership.

## Eight shorter drawings

Select the shorter records whose edge identifiers were missing in v1.32.0. Two of those ten identifiers entered the index at length sixteen in v1.33.0. Compare those two unshortened walks on a common translation cell, then add all ten cards with separate order keys. The eight new drawings bring the index to 644. Each drawing in the nine-, ten-, eleven-, thirteen-, fourteen-, fifteen- and sixteen-letter sheets and the Field Atlas follow-up now has a representative. Many individual words and orders on those sheets still have only a replay record.

Run `python3 tools/verify_short_expansion.py` to check membership, clocks, trace equality, the two cross-length comparisons and the source matches. Pass `--seeds PATH` for the pinned TSV comparison. The seven McNamara cases have independent archived onset windows. The other three use the Field Atlas stop records and translated-read checks in `tools/verify_sweep.py`. The physical stop in each of these three proof records is a sufficient clock after onset. These checks use the archived trajectories. A new simulation of the trillion-move transients is unnecessary to reproduce the drawing comparison.

## The 24-edge family

The [length-five study](FAMILY24.md) gives the marker argument, 33-case reduction, entrance coordinates, five finite states for endpoint comparisons and the Lean reproduction instructions. Use `python3 tools/verify_family24.py --blank` to reconstruct the snapshot and compare the onset window. The default run checks archived data, seed dynamics, all 132 census entries and edge identities without a long simulation. The scope of each formal and computational check is stated in [What is checked](FAMILY24.md#what-is-checked).
