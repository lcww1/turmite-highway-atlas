# LLLRRRLLRLLRLRL

![Head path of LLLRRRLLRLLRLRL over twelve periods and an enlargement of one period](../../images/LLLRRRLLRLLRLRL.png)

| From the blank start | Physical moves |
|---|---:|
| First periodic position | 177 |
| First periodic position and incoming heading | 178 |
| First periodic position, heading and read/write event | 203 |
| Least period | 120 |

Every 120 moves the ant advances **(+2, +2)** in (east, north) coordinates. The orange path is one period. Open and filled circles mark the start and finish of each panel.

**Rule determination. Previously reported.** The volunteer rule map assigns this literal start (or its whole-word mirror) to highway 1,239 by June 2023. [Langton’s Ant Project · rule 22,215, highway 1,239](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=22215&fields=895)

**Drawing.** Earlier rule report. **Ordered traversal.** Earlier rule report. The cited report identifies the same deterministic blank start or a proved opening that fixes its path. This row credits that report for the highway.

**Proof.** Prefix theorem. The opening `LLLRRRLLRLLRLRL` determines the position, heading and old symbol for every finite suffix. The first full event above passes the forward-ray check from a blank replay. [Proof records](../../data/proof-records.json) · [Verification method](../../METHODS.md) · [Every departure of one period](../../data/traces/LLLRRRLLRLLRLRL.csv)

[Open this rule in the atlas](https://lcww1.github.io/turmite-highway-atlas/#LLLRRRLLRLLRLRL) · [Browse the catalogue](../../catalogue/)

<!-- claim-evidence -->
## Check the evidence

Find `LLLRRRLLRLLRLRL/highway`, `LLLRRRLLRLLRLRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLRRRLLRLLRLRL` in the evidence tables.

`python3 tools/evidence.py LLLRRRLLRLLRLRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLRRRLLRLLRLRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLRRRLLRLLRLRL 120 2 2 203
```

[Lean entry for `LLLRRRLLRLLRLRL`](https://github.com/lcww1/turmite-lean/blob/2dc0a68f4153b6b07f2fc59315c0f20cdb7b6393/TurmiteLean/Highways/Atlas.lean) covers every suffix, including the empty one. It certifies the translating tail and its least period. [Axiom audit](https://github.com/lcww1/turmite-lean/blob/e9352f3a74b5a93beb9fddc16df1a159bd3a9af3/studies/verification/prefix-axioms.txt)
<!-- /claim-evidence -->
