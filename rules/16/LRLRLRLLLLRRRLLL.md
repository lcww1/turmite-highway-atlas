# LRLRLRLLLLRRRLLL

![Head path of LRLRLRLLLLRRRLLL over twelve periods and an enlargement of one period](../../images/LRLRLRLLLLRRRLLL.png)

| From the blank start | Physical moves |
|---|---:|
| First periodic position | 638 |
| First periodic position and incoming heading | 639 |
| First periodic position, heading and read/write event | 640 |
| Least period | 88 |

Every 88 moves the ant advances **(-2, -2)** in (east, north) coordinates. The orange path is one period. Open and filled circles mark the start and finish of each panel.

**Rule determination. Previously reported.** The volunteer rule map assigns this literal start (or its whole-word mirror) to highway 25 by June 2023. [Langton’s Ant Project · rule 58,325, highway 25](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=58325&fields=895)

**Drawing.** Earlier rule report. **Ordered traversal.** Earlier rule report. The cited report identifies the same deterministic blank start or a proved opening that fixes its path. This row credits that report for the highway.

**Proof.** Prefix theorem. The opening `LRLRLRLLLLRRRLLL` determines the position, heading and old symbol for every finite suffix. The first full event above passes the forward-ray check from a blank replay. [Proof records](../../data/proof-records.json) · [Verification method](../../METHODS.md) · [Every departure of one period](../../data/traces/LRLRLRLLLLRRRLLL.csv)

[Open this rule in the atlas](https://lcww1.github.io/turmite-highway-atlas/#LRLRLRLLLLRRRLLL) · [Browse the catalogue](../../catalogue/)

<!-- claim-evidence -->
## Check the evidence

Find `LRLRLRLLLLRRRLLL/highway`, `LRLRLRLLLLRRRLLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLRLRLLLLRRRLLL` in the evidence tables.

`python3 tools/evidence.py LRLRLRLLLLRRRLLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLRLRLLLLRRRLLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLRLRLLLLRRRLLL 88 -2 -2 640
```

[Lean entry for `LRLRLRLLLLRRRLLL`](https://github.com/lcww1/turmite-lean/blob/2dc0a68f4153b6b07f2fc59315c0f20cdb7b6393/TurmiteLean/Highways/Atlas.lean) covers every suffix, including the empty one. It certifies the translating tail and its least period. [Axiom audit](https://github.com/lcww1/turmite-lean/blob/e9352f3a74b5a93beb9fddc16df1a159bd3a9af3/studies/verification/prefix-axioms.txt)
<!-- /claim-evidence -->
