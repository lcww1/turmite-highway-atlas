# LRLRLRLRLRLRRLLR

![Head path of LRLRLRLRLRLRRLLR over twelve periods and an enlargement of one period](../../images/LRLRLRLRLRLRRLLR.png)

| From the blank start | Physical moves |
|---|---:|
| First periodic position | 1,382 |
| First periodic position and incoming heading | 1,383 |
| First periodic position, heading and read/write event | 1,383 |
| Least period | 104 |

Every 104 moves the ant advances **(+2, +2)** in (east, north) coordinates. The orange path is one period. Open and filled circles mark the start and finish of each panel.

**Rule determination. Previously reported.** The volunteer rule map assigns this literal start (or its whole-word mirror) to highway 2 by June 2023. [Langton’s Ant Project · rule 39,594, highway 2](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=39594&fields=895)

**Drawing.** Earlier rule report. **Ordered traversal.** Earlier rule report. The cited report identifies the same deterministic blank start or a proved opening that fixes its path. This row credits that report for the highway.

**Proof.** Prefix theorem. The opening `LRLRLRLRLRLRRLLR` determines the position, heading and old symbol for every finite suffix. The first full event above passes the forward-ray check from a blank replay. [Proof records](../../data/proof-records.json) · [Verification method](../../METHODS.md) · [Every departure of one period](../../data/traces/LRLRLRLRLRLRRLLR.csv)

[Open this rule in the atlas](https://lcww1.github.io/turmite-highway-atlas/#LRLRLRLRLRLRRLLR) · [Browse the catalogue](../../catalogue/)

<!-- claim-evidence -->
## Check the evidence

Find `LRLRLRLRLRLRRLLR/highway`, `LRLRLRLRLRLRRLLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLRLRLRLRLRRLLR` in the evidence tables.

`python3 tools/evidence.py LRLRLRLRLRLRRLLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLRLRLRLRLRRLLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLRLRLRLRLRRLLR 104 2 2 1383
```

[Lean entry for `LRLRLRLRLRLRRLLR`](https://github.com/lcww1/turmite-lean/blob/2dc0a68f4153b6b07f2fc59315c0f20cdb7b6393/TurmiteLean/Highways/Atlas.lean) covers every suffix, including the empty one. It certifies the translating tail and its least period. [Axiom audit](https://github.com/lcww1/turmite-lean/blob/e9352f3a74b5a93beb9fddc16df1a159bd3a9af3/studies/verification/prefix-axioms.txt)
<!-- /claim-evidence -->
