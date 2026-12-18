# LLLLRRRRLLLRLLL

![Head path of LLLLRRRRLLLRLLL over twelve periods and an enlargement of one period](../../images/LLLLRRRRLLLRLLL.png)

| From the blank start | Physical moves |
|---|---:|
| First periodic position | 9,475,046 |
| First periodic position and incoming heading | 9,475,047 |
| First periodic position, heading and read/write event | 9,475,363 |
| Least period | 70 |

Every 70 moves the ant advances **(-1, +1)** in (east, north) coordinates. The orange path is one period. Open and filled circles mark the start and finish of each panel.

**Rule determination. Previously reported.** The volunteer rule map assigns this literal start (or its whole-word mirror) to highway 765 by June 2023. [Langton’s Ant Project · rule 30,479, highway 765](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=30479&fields=895)

**Drawing.** Earlier rule report. **Ordered traversal.** Earlier rule report. The cited report identifies the same deterministic blank start or a proved opening that fixes its path. This row credits that report for the highway.

**Proof.** Survey certificate. The first full event above passes the forward-ray check from a blank replay. [Proof records](../../data/proof-records.json) · [Verification method](../../METHODS.md) · [Every departure of one period](../../data/traces/LLLLRRRRLLLRLLL.csv)

[Open this rule in the atlas](https://lcww1.github.io/turmite-highway-atlas/#LLLLRRRRLLLRLLL) · [Browse the catalogue](../../catalogue/)

<!-- claim-evidence -->
## Check the evidence

Find `LLLLRRRRLLLRLLL/highway`, `LLLLRRRRLLLRLLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLLRRRRLLLRLLL` in the evidence tables.

`python3 tools/evidence.py LLLLRRRRLLLRLLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLLRRRRLLLRLLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLLRRRRLLLRLLL 70 -1 1 9475363
```
<!-- /claim-evidence -->
