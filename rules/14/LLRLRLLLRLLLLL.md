# LLRLRLLLRLLLLL

![Head path of LLRLRLLLRLLLLL over twelve periods and an enlargement of one period](../../images/LLRLRLLLRLLLLL.png)

| From the blank start | Physical moves |
|---|---:|
| First periodic position | 6,615,165 |
| First periodic position and incoming heading | 6,615,166 |
| First periodic position, heading and read/write event | 6,615,169 |
| Least period | 1,812 |

Every 1,812 moves the ant advances **(+2, +2)** in (east, north) coordinates. The orange path is one period. Open and filled circles mark the start and finish of each panel.

**Rule determination. Earlier escape flag.** The volunteer project flagged escape in April 2019 and left the period undetermined. This certificate supplies the period and proves continued translation. [Langton’s Ant Project · rule 16,107, ID 1](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=16107&fields=895)

**Drawing.** Unassessed. **Ordered traversal.** Unassessed. The earlier source records escape only. Shape priority for this rule is unassessed.

**Proof.** Survey certificate. The first full event above passes the forward-ray check from a blank replay. [Proof records](../../data/proof-records.json) · [Verification method](../../METHODS.md) · [Every departure of one period](../../data/traces/LLRLRLLLRLLLLL.csv)

[Open this rule in the atlas](https://lcww1.github.io/turmite-highway-atlas/#LLRLRLLLRLLLLL) · [Browse the catalogue](../../catalogue/)

<!-- claim-evidence -->
## Check the evidence

Find `LLRLRLLLRLLLLL/highway`, `LLRLRLLLRLLLLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRLRLLLRLLLLL` in the evidence tables.

`python3 tools/evidence.py LLRLRLLLRLLLLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRLRLLLRLLLLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRLRLLLRLLLLL 1812 2 2 6615169
```
<!-- /claim-evidence -->
