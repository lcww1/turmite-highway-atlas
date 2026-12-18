# LRLRRLRRRLRRLRLR

![Head path of LRLRRLRRRLRRLRLR over twelve periods and an enlargement of one period](../../images/LRLRRLRRRLRRLRL.png)

| From the blank start | Physical moves |
|---|---:|
| First periodic position | 1,568 |
| First periodic position and incoming heading | 1,569 |
| First periodic position, heading and read/write event | 1,677 |
| Least period | 210 |

Every 210 moves the ant advances **(+1, +3)** in (east, north) coordinates. The orange path is one period. Open and filled circles mark the start and finish of each panel.

**Rule determination. Previously reported.** The volunteer rule map assigns this literal start (or its whole-word mirror) to highway 296 by June 2023. [Langton’s Ant Project · rule 44,506, highway 296](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=44506&fields=895)

**Drawing.** Earlier rule report. **Ordered traversal.** Earlier rule report. The cited report identifies the same deterministic blank start or a proved opening that fixes its path. This row credits that report for the highway.

**Proof.** Prefix theorem. The opening `LRLRRLRRRLRRLRL` determines the position, heading and old symbol for every finite suffix. The first full event above passes the forward-ray check from a blank replay. [Proof records](../../data/proof-records.json) · [Verification method](../../METHODS.md) · [Every departure of one period](../../data/traces/LRLRRLRRRLRRLRL.csv)

[Open this rule in the atlas](https://lcww1.github.io/turmite-highway-atlas/#LRLRRLRRRLRRLRLR) · [Browse the catalogue](../../catalogue/)

<!-- claim-evidence -->
## Check the evidence

Find `LRLRRLRRRLRRLRLR/highway`, `LRLRRLRRRLRRLRLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLRRLRRRLRRLRLR` in the evidence tables.

`python3 tools/evidence.py LRLRRLRRRLRRLRLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLRRLRRRLRRLRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLRRLRRRLRRLRLR 210 1 3 1677
```

[Lean entry for `LRLRRLRRRLRRLRL`](https://github.com/lcww1/turmite-lean/blob/2dc0a68f4153b6b07f2fc59315c0f20cdb7b6393/TurmiteLean/Highways/Atlas.lean) covers every suffix, including the empty one. It certifies the translating tail and its least period. [Axiom audit](https://github.com/lcww1/turmite-lean/blob/e9352f3a74b5a93beb9fddc16df1a159bd3a9af3/studies/verification/prefix-axioms.txt)

The shared trace records old symbols. Compute each write modulo 16 for this literal word.
<!-- /claim-evidence -->
