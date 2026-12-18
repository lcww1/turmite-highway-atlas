# LRLRLRLLLLLLRLLL

![Head path of LRLRLRLLLLLLRLLL over twelve periods and an enlargement of one period](../../images/LRLRLRLLLLLLRLLL.png)

| From the blank start | Physical moves |
|---|---:|
| First periodic position | 1,685 |
| First periodic position and incoming heading | 1,686 |
| First periodic position, heading and read/write event | 1,686 |
| Least period | 88 |

Every 88 moves the ant advances **(-2, -2)** in (east, north) coordinates. The orange path is one period. Open and filled circles mark the start and finish of each panel.

**Rule determination. Previously reported.** The volunteer rule map assigns this literal start (or its whole-word mirror) to highway 25 by June 2023. [Langton’s Ant Project · rule 61,397, highway 25](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=61397&fields=895)

**Drawing.** Earlier rule report. **Ordered traversal.** Earlier rule report. The cited report identifies the same deterministic blank start or a proved opening that fixes its path. This row credits that report for the highway.

**Proof.** Prefix theorem. The opening `LRLRLRLLLLLLRLLL` determines the position, heading and old symbol for every finite suffix. The first full event above passes the forward-ray check from a blank replay. [Proof records](../../data/proof-records.json) · [Verification method](../../METHODS.md) · [Every departure of one period](../../data/traces/LRLRLRLLLLLLRLLL.csv)

[Open this rule in the atlas](https://lcww1.github.io/turmite-highway-atlas/#LRLRLRLLLLLLRLLL) · [Browse the catalogue](../../catalogue/)

<!-- claim-evidence -->
## Check the evidence

Find `LRLRLRLLLLLLRLLL/highway`, `LRLRLRLLLLLLRLLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLRLRLLLLLLRLLL` in the evidence tables.

`python3 tools/evidence.py LRLRLRLLLLLLRLLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLRLRLLLLLLRLLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLRLRLLLLLLRLLL 88 -2 -2 1686
```

[Lean entry for `LRLRLRLLLLLLRLLL`](https://github.com/lcww1/turmite-lean/blob/2dc0a68f4153b6b07f2fc59315c0f20cdb7b6393/TurmiteLean/Highways/Atlas.lean) covers every suffix, including the empty one. It certifies the translating tail and its least period. [Axiom audit](https://github.com/lcww1/turmite-lean/blob/e9352f3a74b5a93beb9fddc16df1a159bd3a9af3/studies/verification/prefix-axioms.txt)
<!-- /claim-evidence -->
