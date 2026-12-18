# LLRRRLRLLRLRRRRR

![Head path of LLRRRLRLLRLRRRRR over twelve periods and an enlargement of one period](../../images/LLRRRLRLLRLRRRR.png)

| From the blank start | Physical moves |
|---|---:|
| First periodic position | 194 |
| First periodic position and incoming heading | 195 |
| First periodic position, heading and read/write event | 195 |
| Least period | 206 |

Every 206 moves the ant advances **(-5, -5)** in (east, north) coordinates. The orange path is one period. Open and filled circles mark the start and finish of each panel.

**Rule determination. Previously reported.** The volunteer rule map assigns this literal start (or its whole-word mirror) to highway 238 by June 2023. [Langton’s Ant Project · rule 64,092, highway 238](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=64092&fields=895)

**Drawing.** Earlier rule report. **Ordered traversal.** Earlier rule report. The cited report identifies the same deterministic blank start or a proved opening that fixes its path. This row credits that report for the highway.

**Proof.** Prefix theorem. The opening `LLRRRLRLLRLRRRR` determines the position, heading and old symbol for every finite suffix. The first full event above passes the forward-ray check from a blank replay. [Proof records](../../data/proof-records.json) · [Verification method](../../METHODS.md) · [Every departure of one period](../../data/traces/LLRRRLRLLRLRRRR.csv)

[Open this rule in the atlas](https://lcww1.github.io/turmite-highway-atlas/#LLRRRLRLLRLRRRRR) · [Browse the catalogue](../../catalogue/)

<!-- claim-evidence -->
## Check the evidence

Find `LLRRRLRLLRLRRRRR/highway`, `LLRRRLRLLRLRRRRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRRRLRLLRLRRRRR` in the evidence tables.

`python3 tools/evidence.py LLRRRLRLLRLRRRRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRRRLRLLRLRRRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRRRLRLLRLRRRRR 206 -5 -5 195
```

[Lean entry for `LLRRRLRLLRLRRRR`](https://github.com/lcww1/turmite-lean/blob/2dc0a68f4153b6b07f2fc59315c0f20cdb7b6393/TurmiteLean/Highways/Atlas.lean) covers every suffix, including the empty one. It certifies the translating tail and its least period. [Axiom audit](https://github.com/lcww1/turmite-lean/blob/e9352f3a74b5a93beb9fddc16df1a159bd3a9af3/studies/verification/prefix-axioms.txt)

The shared trace records old symbols. Compute each write modulo 16 for this literal word.
<!-- /claim-evidence -->
