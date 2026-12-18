# LLRRLRLLRLRLLLL

![Head path of LLRRLRLLRLRLLLL over twelve periods and an enlargement of one period](../../images/LLRRLRLLRLRLLLL.png)

| From the blank start | Physical moves |
|---|---:|
| First periodic position | 268,323,680 |
| First periodic position and incoming heading | 268,323,681 |
| First periodic position, heading and read/write event | 268,323,683 |
| Least period | 716 |

Every 716 moves the ant advances **(+6, -6)** in (east, north) coordinates. The orange path is one period. Open and filled circles mark the start and finish of each panel.

**Rule determination. Apparently novel.** No earlier blank-start highway determination for this literal word or its mirror was located in the sources reviewed. [Volunteer rule 31,443 · ID 0](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=31443&fields=895)

**Drawing.** Earlier footprint. **Ordered traversal.** Earlier traversal. Langton’s Ant Project recorded rule 90,831,571 on 2022-06-29. Its certified replay follows the same 716 turns per period, allowing a change of starting step and a mirror. [Earlier numbered rule](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=90831571&fields=895) [Shape comparison and scope](../../SHAPES.md)

**Proof.** Survey certificate. The first full event above passes the forward-ray check from a blank replay. [Proof records](../../data/proof-records.json) · [Verification method](../../METHODS.md) · [Every departure of one period](../../data/traces/LLRRLRLLRLRLLLL.csv)

[Open this rule in the atlas](https://lcww1.github.io/turmite-highway-atlas/#LLRRLRLLRLRLLLL) · [Browse the catalogue](../../catalogue/)

<!-- claim-evidence -->
## Check the evidence

Find `LLRRLRLLRLRLLLL/highway`, `LLRRLRLLRLRLLLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRRLRLLRLRLLLL` in the evidence tables.

`python3 tools/evidence.py LLRRLRLLRLRLLLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRRLRLLRLRLLLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRRLRLLRLRLLLL 716 6 -6 268323683
```
<!-- /claim-evidence -->
