# Check a claim

Start in the repository root. Python 3 with its standard library suffices for the first example.

```sh
python3 tools/verify_two.py .
python3 data/fixtures/p14784-near-miss/verify.py --trace
```

The first check replays two blank starts on a sparse board, checks the [forward rays](METHODS.md#checking-an-infinite-tail-from-finite-data), tests both trace digests and compares the actual CSV bytes. The path, pose and read clocks are 38, 39, 39 for `LLR` and 38, 39, 55 for `LLRLLR`. The latter fails at 54 despite closing in pose. The second check compares two supplied finite boards. Its first different read, turn and landing are at offsets 0, 12 and 13. This is a failed entry. It leaves later escape open.

## GPU frontier

[Rebuild the 1,244 cases](FRONTIER.md) to check the physical clocks using C++ and C, reconstruct the measured entrances and run Lean. Only propagation from the stated entrance is a Lean claim about the blank orbit.

## Look up a claim

```sh
python3 tools/evidence.py LLRLLR
python3 tools/evidence.py LRRLRLLR
python3 tools/evidence.py order206
python3 tools/evidence.py 892/265
python3 tools/evidence.py 972/389
python3 tools/evidence.py 1052/160
python3 tools/evidence.py 1132/610
python3 tools/evidence.py 1212/251
python3 tools/evidence.py 1292/14
python3 tools/evidence.py LRLLLRRLRLL
```

The lookup checks local evidence file hashes, displays source revisions and prints available commands. The literal word preserves the initial phase. The extra `order206` selector resolves the published 189-letter witness. Lookups never execute a command from the CSV or fetch a remote file.

| Source | Unit and interpretation |
|---|---|
| [Ledger](data/coverage/rules.csv) | One L-first spelling through length 16. The headline status follows the [coverage rules](https://lcww1.github.io/turmite-highway-atlas/coverage-notes.html). |
| [Claims](data/claims.csv) | A unique `claim_id` names a subject and observable. `start`, `assertion`, `value` and `assumptions` state the proposition or observation. A highway value gives the period and signed east, north displacement. Only a separate least-period claim asserts minimality in this index. |
| [Evidence](data/evidence.csv) | Join on `claim_id`. Each row gives one method, scope and source. `basis_claim_id` links an inherited or conditional result to its prerequisite. `locator` gives a word, declaration, receipt digest, one-based CSV line including the header, or one-based JSON item. Gzip references use decompressed lines. |
| [Provenance](data/highways.csv) | Prior reports, drawing matches and traversal matches are independent of verification method. |

A blank commit means the current checkout. The SHA-256 column hashes the entire local source named by `path`. For another checkout use `repo` at `commit` and the named declaration. Audit paths resolve in that same revision. A family theorem requires matching the listed opening or member. Read its hypotheses before transferring it to a word. Commands use the named checkout and study working directory.

**Availability** distinguishes included files, included records, pinned source, pinned records and digest-only dependencies. For digest-only rows the included table identifies a missing export by its digest. A missing audit path means this row supplies no separate axiom report. A blank command means no automatic rerun is specified. A finite inventory entry describes what the search recorded, without a bound on all later behaviour.

## Literal replay

For ordinary illustrated traces compile the C++17 checker. For the full frontier, including `LRRLRRLLLLLRLRRL`, use the [larger-board build](FRONTIER.md#how-a-case-qualifies) with `-DLARGE_BOARD`. The three largest traces use their own compressed sheet checkers, linked on the cards. Some approaches take billions of moves.

```sh
c++ -O3 -std=c++17 tools/replay.cpp -o replay
./replay LLRLLR 18 -1 -1 55 > period.csv
diff -u data/traces/LLRLLR.csv period.csv
```

[replay.cpp](tools/replay.cpp) recovers the three earliest clocks and checks leastness. [walker.hpp](tools/walker.hpp) checks the physical period and forward rays. A digest verifies bytes. Only replaying the walk and checking propagation establishes the dynamical claim by this method.

## Formal proofs

[TurmiteLean’s revision guide](https://github.com/lcww1/turmite-lean/tree/e9352f3a74b5a93beb9fddc16df1a159bd3a9af3/studies/verification) includes the Lean 4.34.1 build and axiom commands. From a fresh copy run `python3 studies/verification/check_prefix.py`. Use `--all` for all 86 opening entries. [Check a square or strip exclusion](data/coverage/proofs/).

* For [LLRLLR](rules/06/LLRLLR.md), the universal prefix theorem fixes positions, incoming headings and old symbols. Writes depend on literal length. The path and read onsets have separate Lean proofs.
* [Homing ants at θ = 1](https://github.com/lcww1/turmite-lean/tree/d0911a69a5e3dad2768f0755febd9e313f041b9c/studies/face-parity/equality) proves a square-root distance bound and 80 literal exclusions. The [roster](data/coverage/homing-equality.csv) matches the pinned study. The 70 new records cite both the corresponding theorem in BoundaryCases.lean and [Josh Miller’s estimate for time in uncharged rooms](https://github.com/josh150/homing-ants/blob/676973e9749ace20fe60731800acd8915ff425cd/proof/AllFollow.lean#L248). The study replay checks the original walker transfer and all equality cases with Lean 4.37.0. Ten earlier even-run proofs keep their attribution.
* [Homing ants](https://github.com/lcww1/turmite-lean/tree/0cd7bc4133dc38b270885f8316db51aa4316c7a7/studies/face-parity/atlas) gives 360 literal blank-start exclusions. Each of the 134 new claims cites both [Josh Miller’s room bound](https://github.com/josh150/homing-ants/tree/676973e9749ace20fe60731800acd8915ff425cd) and the declaration in AtlasLiteral.lean. The [theorem list](data/coverage/homing.csv) is an exact copy of the pinned study table. The study checker recompiles the walker with Lean 4.37.0 in Miller’s environment and checks both the coordinate change and the positional conclusion. The earlier 226 proof assignments remain intact.
* [Starting-room recurrence](https://github.com/lcww1/turmite-lean/tree/35db5b8d634bb0183cd04427874605dec380cd3a/studies/face-parity) proves 21 exclusions from blank and a lower bound on the fraction of every prefix spent in the starting room. The [word table](data/coverage/face-parity.csv) is a byte copy of `studies/face-parity/theorems.csv` at that revision. Run `python3 -B studies/face-parity/check.py` there to check both literal spellings, each rate, the axiom report and a fresh kernel replay. Each mirror pair counts once.
* [LLLRR reflection](https://github.com/lcww1/turmite-lean/tree/9b4d631c229ab18913abc1131300162fc13b6da5/studies/lllrr) uses [Josh Miller’s finite-start proof](https://github.com/josh150/rrrll-finite-starts/tree/281f753996d91165139c4d9750fe4defdf0fe660). Run `python3 -B studies/lllrr/check.py` in the linked TurmiteLean revision. From blank, the same path excludes LLLRRLLLRR and LLLRRLLLRRLLLRR. In this atlas, `python3 tools/evidence.py LLLRR` traces the exclusion, growth order, recurring site and unbounded first returns to both sources. The atlas tests check references and do not rerun Lean.
* [Five earlier short exclusions](https://github.com/lcww1/turmite-lean/tree/daa78c05a96bcf2d696c5e1974a9f35bafd7d0d2/studies/short-exclusions) include four proofs from blank. For LRLRRR, the claim records the [externally verified entrance](https://github.com/lcww1/turmite-field-atlas/tree/248f9e86d25cbeaa4a79e2341a9abdb4e4a0240b/data/short-sweep/exclusions) as an assumption of the Lean proof. Exact powers inherit that assumption. Compare `python3 tools/evidence.py LRLRRR` with `python3 tools/evidence.py LLRRLRLL`.
* For [LRRLRLLR](https://github.com/lcww1/turmite-lean/tree/311e11f12348f532ba13474dce2472d72ba96df5/studies/short-sweep/exit), the simulation supplies the entrance from blank. The theorem assumes the pose and colours in the forward rays. Area claims also require prior visitation information.
* The [period-1,292 study](PERIOD1292.md) covers 1,456 orders, eight references and the seven-letter exchange experiment. Use `1292/0` through `1292/1455` or an exact spelling.
* The [period-1,212 study](PERIOD1212.md) covers 1,170 orders, seven references and the excursion exchange theorem. Use `1212/0` through `1212/1169` or an exact spelling.
* The [period-1,132 study](PERIOD1132.md) covers 924 orders, the six-reference constructions and the competing 21-turn family. Use `1132/0` through `1132/923` or an exact spelling.
* The [period-1,052 study](PERIOD1052.md) covers all 715 orders and both extensions to reference sixteen. Use `1052/0` through `1052/714` or an exact spelling. Lean checks the 25-choice constructions and three competing highways. Shortest extension lengths come from separate finite searches.
* The [period-972 study](PERIOD972.md) covers all 540 orders and the shared suffix extended to reference fifteen. Use `972/0` through `972/539` or a literal spelling. The optimality check is an exhaustive unwrapped computation. Individual highway proofs and the common suffix constructions have separate Lean certificates.
* The [period-892 study](PERIOD892.md) includes 397 blank rules at reference twelve and eight further witnesses at references thirteen and fourteen. Use `892/0` through `892/395` for primary rules or the literal spelling for any example. The onset records use independent replay. The per-word proofs establish entry, traversal and least period. The [shared suffix](data/family-24/period-892/Shared.lean) has separate theorems for the three reference lengths.
* [Order 206](PERIOD812.md) has computational onsets of 61,360, 61,361 and 61,718. The [formal witness](data/family-24/period-812/Order206.lean) uses entrance 61,965. This example belongs to the longer-word study.

## Regenerate and check the release

Use Python 3.12 or later. Update `data/coverage/edition-date.txt` when the inventory changes. Run the three builders without `--check` to regenerate. The coverage builder updates the landing pages and [summary](data/coverage/summary.json). The claims builder owns the marked evidence section in every rule card. The [open-problem register](data/open-problems/) pairs its fixed cohort with current classifications and source clocks. The following checks leave the checkout unchanged.

```sh
python3 -B tools/build_coverage.py --check
python3 -B tools/build_claims.py --check
python3 -B tools/build_problems.py --check
python3 -B tools/test_problems.py
python3 -B tools/verify_exclusions.py
python3 -B tools/verify.py
python3 -B tools/check_navigation.py
python3 -B tools/test_evidence.py
```

The catalogue checker validates trace consistency, plates and prefix families. It does not repeat every long simulation. [Per-study checks](CHANGELOG.md#reproduce-a-record) cover specialised evidence. For a downloaded release, verify the ZIP against its accompanying SHA-256 file separately.

## Website and research archive

The [website](https://lcww1.github.io/turmite-highway-atlas/) includes the static pages, their local link targets and the files used by the interactive viewers. The repository and [release ZIP](https://github.com/lcww1/turmite-highway-atlas/releases/latest) include the full research archive. Use either of those for reproduction, including search inputs, deferred branches, source code and individual Markdown rule cards.

For the 24-edge studies from period 1,132 onwards the deployed site links to evidence files in the same Git revision using GitHub raw URLs. The ZIP keeps relative links to the local copies. A deployment can be reproduced from a tagged checkout with `GITHUB_SHA=$(git rev-parse HEAD) python3 -B tools/build_pages.py /path/to/new-directory`.

The [Pages workflow](.github/workflows/pages.yml) stages a web edition below the [GitHub Pages size limit](https://docs.github.com/en/pages/getting-started-with-github-pages/github-pages-limits). Run `python3 -B tools/build_pages.py /path/to/new-directory` from a checkout to inspect it. The builder follows links from published HTML. When adding a download built dynamically in JavaScript, include its path in [the web build](tools/build_pages.py) and check the staged site.
