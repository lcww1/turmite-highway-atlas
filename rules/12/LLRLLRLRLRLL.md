# LLRLLRLRLRLL

![Head path of LLRLLRLRLRLL over twelve periods and an enlargement of one period](../../images/LLRLLR.png)

| From the blank start | Physical moves |
|---|---:|
| First periodic position | 38 |
| First periodic position and incoming heading | 39 |
| First periodic position, heading and read/write event | 55 |
| Least period | 18 |

Every 18 moves the ant advances **(-1, -1)** in (east, north) coordinates. The orange path is one period. Open and filled circles mark the start and finish of each panel.

**Rule determination. Previously reported.** The volunteer rule map assigns this literal start (or its whole-word mirror) to highway 14 by June 2023. [Langton’s Ant Project · rule 3,419, highway 14](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=3419&fields=895) · [McNamara · rectangle certificate](https://github.com/timClicks/turmite-autoresearch/blob/a9dfa4db41fd804621538207b652c955bd8db982/experiments/archive/2026-10-highway-decider/results/decide_all.csv#L3051)

**Drawing.** Earlier rule report. **Ordered traversal.** Earlier rule report. The cited report identifies the same deterministic blank start or a proved opening that fixes its path. This row credits that report for the highway.

**Proof.** Prefix theorem. The opening `LLRLLR` determines the position, heading and old symbol for every finite suffix. The first full event above passes the forward-ray check from a blank replay. [Proof records](../../data/proof-records.json) · [Verification method](../../METHODS.md) · [Every departure of one period](../../data/traces/LLRLLR.csv)

[Open this rule in the atlas](https://lcww1.github.io/turmite-highway-atlas/#LLRLLRLRLRLL) · [Browse the catalogue](../../catalogue/)

<!-- claim-evidence -->
## Check the evidence

Find `LLRLLRLRLRLL/highway`, `LLRLLRLRLRLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRLLRLRLRLL` in the evidence tables.

`python3 tools/evidence.py LLRLLRLRLRLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRLLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRLLRLRLRLL 18 -1 -1 55
```

[Lean entry for `LLRLLR`](https://github.com/lcww1/turmite-lean/blob/2dc0a68f4153b6b07f2fc59315c0f20cdb7b6393/TurmiteLean/Highways/Atlas.lean) covers every suffix, including the empty one. It certifies the translating tail and its least period. [Axiom audit](https://github.com/lcww1/turmite-lean/blob/e9352f3a74b5a93beb9fddc16df1a159bd3a9af3/studies/verification/prefix-axioms.txt)

[Exact path and read onsets](https://github.com/lcww1/turmite-lean/blob/2dc0a68f4153b6b07f2fc59315c0f20cdb7b6393/TurmiteLean/Highways/LLRLLR.lean) also have Lean proofs. The replay checks the intermediate pose onset.

The shared trace records old symbols. Compute each write modulo 12 for this literal word.
<!-- /claim-evidence -->
