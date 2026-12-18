# LRLRLRLLLLLLRRLR

![Head path of LRLRLRLLLLLLRRLR over twelve periods and an enlargement of one period](../../images/LRLRLRLLLLLLRRLR.png)

| From the blank start | Physical moves |
|---|---:|
| First periodic position | 3,997 |
| First periodic position and incoming heading | 3,998 |
| First periodic position, heading and read/write event | 3,999 |
| Least period | 88 |

Every 88 moves the ant advances **(+2, -2)** in (east, north) coordinates. The orange path is one period. Open and filled circles mark the start and finish of each panel.

**Rule determination. Previously reported.** The volunteer rule map assigns this literal start (or its whole-word mirror) to highway 62 by June 2023. [Langton’s Ant Project · rule 45,098, highway 62](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=45098&fields=895)

**Drawing.** Earlier rule report. **Ordered traversal.** Earlier rule report. The cited report identifies the same deterministic blank start or a proved opening that fixes its path. This row credits that report for the highway.

**Proof.** Prefix theorem. The opening `LRLRLRLLLLLLRRLR` determines the position, heading and old symbol for every finite suffix. The first full event above passes the forward-ray check from a blank replay. [Proof records](../../data/proof-records.json) · [Verification method](../../METHODS.md) · [Every departure of one period](../../data/traces/LRLRLRLLLLLLRRLR.csv)

[Open this rule in the atlas](https://lcww1.github.io/turmite-highway-atlas/#LRLRLRLLLLLLRRLR) · [Browse the catalogue](../../catalogue/)

<!-- claim-evidence -->
## Check the evidence

Find `LRLRLRLLLLLLRRLR/highway`, `LRLRLRLLLLLLRRLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLRLRLLLLLLRRLR` in the evidence tables.

`python3 tools/evidence.py LRLRLRLLLLLLRRLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLRLRLLLLLLRRLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLRLRLLLLLLRRLR 88 2 -2 3999
```

[Lean entry for `LRLRLRLLLLLLRRLR`](https://github.com/lcww1/turmite-lean/blob/2dc0a68f4153b6b07f2fc59315c0f20cdb7b6393/TurmiteLean/Highways/Atlas.lean) covers every suffix, including the empty one. It certifies the translating tail and its least period. [Axiom audit](https://github.com/lcww1/turmite-lean/blob/e9352f3a74b5a93beb9fddc16df1a159bd3a9af3/studies/verification/prefix-axioms.txt)
<!-- /claim-evidence -->
