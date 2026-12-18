# LRRLRLRRLRLL

![Head path of LRRLRLRRLRLL over twelve periods and an enlargement of one period](../../images/LRRLRLRRLRLL.png)

| From the blank start | Physical moves |
|---|---:|
| First periodic position | 501,869,307 |
| First periodic position and incoming heading | 501,869,308 |
| First periodic position, heading and read/write event | 501,869,324 |
| Least period | 308 |

Every 308 moves the ant advances **(+2, -2)** in (east, north) coordinates. The orange path is one period. Open and filled circles mark the start and finish of each panel.

**Rule determination. Apparently novel.** No earlier blank-start highway determination for this literal word or its mirror was located in the sources reviewed. [Volunteer rule 3,369 · ID 0](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=3369&fields=895)

**Drawing.** Earlier footprint. **Ordered traversal.** Earlier traversal. Langton’s Ant Project recorded rule 2,923,817 on 2020-05-27. Its certified replay follows the same 308 turns per period, allowing a change of starting step and a mirror. [Earlier numbered rule](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=2923817&fields=895) [Shape comparison and scope](../../SHAPES.md)

**Proof.** Survey certificate. The first full event above passes the forward-ray check from a blank replay. [Proof records](../../data/proof-records.json) · [Verification method](../../METHODS.md) · [Every departure of one period](../../data/traces/LRRLRLRRLRLL.csv)

[Open this rule in the atlas](https://lcww1.github.io/turmite-highway-atlas/#LRRLRLRRLRLL) · [Browse the catalogue](../../catalogue/)

<!-- claim-evidence -->
## Check the evidence

Find `LRRLRLRRLRLL/highway`, `LRRLRLRRLRLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRRLRLRRLRLL` in the evidence tables.

`python3 tools/evidence.py LRRLRLRRLRLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRRLRLRRLRLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRRLRLRRLRLL 308 2 -2 501869324
```
<!-- /claim-evidence -->
