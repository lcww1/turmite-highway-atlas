# LLLRRLRRRLRLRRL

![Head path of LLLRRLRRRLRLRRL over twelve periods and an enlargement of one period](../../images/LLLRRLRRRLRLRRL.png)

| From the blank start | Physical moves |
|---|---:|
| First periodic position | 523,651,029 |
| First periodic position and incoming heading | 523,651,030 |
| First periodic position, heading and read/write event | 523,651,152 |
| Least period | 196 |

Every 196 moves the ant advances **(-2, +0)** in (east, north) coordinates. The orange path is one period. Open and filled circles mark the start and finish of each panel.

**Rule determination. Apparently novel.** No earlier blank-start highway determination for this literal word or its mirror was located in the sources reviewed. [Volunteer rule 18,983 · ID 0](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=18983&fields=895)

**Drawing.** Earlier footprint. **Ordered traversal.** Earlier traversal. Langton’s Ant Project recorded rule 51,628,583 on 2022-02-05. Its certified replay follows the same 196 turns per period, allowing a change of starting step and a mirror. [Earlier numbered rule](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=51628583&fields=895) [Shape comparison and scope](../../SHAPES.md)

**Proof.** Survey certificate. The first full event above passes the forward-ray check from a blank replay. [Proof records](../../data/proof-records.json) · [Verification method](../../METHODS.md) · [Every departure of one period](../../data/traces/LLLRRLRRRLRLRRL.csv)

[Open this rule in the atlas](https://lcww1.github.io/turmite-highway-atlas/#LLLRRLRRRLRLRRL) · [Browse the catalogue](../../catalogue/)

<!-- claim-evidence -->
## Check the evidence

Find `LLLRRLRRRLRLRRL/highway`, `LLLRRLRRRLRLRRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLRRLRRRLRLRRL` in the evidence tables.

`python3 tools/evidence.py LLLRRLRRRLRLRRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLRRLRRRLRLRRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLRRLRRRLRLRRL 196 -2 0 523651152
```
<!-- /claim-evidence -->
