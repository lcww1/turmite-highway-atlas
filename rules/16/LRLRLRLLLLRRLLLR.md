# LRLRLRLLLLRRLLLR

![Head path of LRLRLRLLLLRRLLLR over twelve periods and an enlargement of one period](../../images/LRLRLRLLLLRRLLLR.png)

| From the blank start | Physical moves |
|---|---:|
| First periodic position | 2,651 |
| First periodic position and incoming heading | 2,652 |
| First periodic position, heading and read/write event | 2,652 |
| Least period | 88 |

Every 88 moves the ant advances **(-2, -2)** in (east, north) coordinates. The orange path is one period. Open and filled circles mark the start and finish of each panel.

**Rule determination. Previously reported.** The volunteer rule map assigns this literal start (or its whole-word mirror) to highway 62 by June 2023. [Langton’s Ant Project · rule 35,882, highway 62](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=35882&fields=895)

**Drawing.** Earlier rule report. **Ordered traversal.** Earlier rule report. The cited report identifies the same deterministic blank start or a proved opening that fixes its path. This row credits that report for the highway.

**Proof.** Prefix theorem. The opening `LRLRLRLLLLRRLLLR` determines the position, heading and old symbol for every finite suffix. The first full event above passes the forward-ray check from a blank replay. [Proof records](../../data/proof-records.json) · [Verification method](../../METHODS.md) · [Every departure of one period](../../data/traces/LRLRLRLLLLRRLLLR.csv)

[Open this rule in the atlas](https://lcww1.github.io/turmite-highway-atlas/#LRLRLRLLLLRRLLLR) · [Browse the catalogue](../../catalogue/)

<!-- claim-evidence -->
## Check the evidence

Find `LRLRLRLLLLRRLLLR/highway`, `LRLRLRLLLLRRLLLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLRLRLLLLRRLLLR` in the evidence tables.

`python3 tools/evidence.py LRLRLRLLLLRRLLLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLRLRLLLLRRLLLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLRLRLLLLRRLLLR 88 -2 -2 2652
```

[Lean entry for `LRLRLRLLLLRRLLLR`](https://github.com/lcww1/turmite-lean/blob/2dc0a68f4153b6b07f2fc59315c0f20cdb7b6393/TurmiteLean/Highways/Atlas.lean) covers every suffix, including the empty one. It certifies the translating tail and its least period. [Axiom audit](https://github.com/lcww1/turmite-lean/blob/e9352f3a74b5a93beb9fddc16df1a159bd3a9af3/studies/verification/prefix-axioms.txt)
<!-- /claim-evidence -->
