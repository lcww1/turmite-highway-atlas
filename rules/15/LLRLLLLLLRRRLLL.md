# LLRLLLLLLRRRLLL

![Head path of LLRLLLLLLRRRLLL over twelve periods and an enlargement of one period](../../images/LLRLLLLLLRRRLLL.png)

| From the blank start | Physical moves |
|---|---:|
| First periodic position | 10,556 |
| First periodic position and incoming heading | 10,557 |
| First periodic position, heading and read/write event | 10,559 |
| Least period | 208 |

Every 208 moves the ant advances **(-2, -2)** in (east, north) coordinates. The orange path is one period. Open and filled circles mark the start and finish of each panel.

**Rule determination. Previously reported.** The volunteer rule map assigns this literal start (or its whole-word mirror) to highway 1,539 by June 2023. [Langton’s Ant Project · rule 29,179, highway 1,539](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=29179&fields=895)

**Drawing.** Earlier rule report. **Ordered traversal.** Earlier rule report. The cited report identifies the same deterministic blank start or a proved opening that fixes its path. This row credits that report for the highway.

**Proof.** East-frontier theorem. The first full event above passes the forward-ray check from a blank replay. [Proof records](../../data/proof-records.json) · [Verification method](../../METHODS.md) · [Every departure of one period](../../data/traces/LLRLLLLLLRRRLLL.csv)

[Open this rule in the atlas](https://lcww1.github.io/turmite-highway-atlas/#LLRLLLLLLRRRLLL) · [Browse the catalogue](../../catalogue/)

<!-- claim-evidence -->
## Check the evidence

Find `LLRLLLLLLRRRLLL/highway`, `LLRLLLLLLRRRLLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRLLLLLLRRRLLL` in the evidence tables.

`python3 tools/evidence.py LLRLLLLLLRRRLLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRLLLLLLRRRLLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRLLLLLLRRRLLL 208 -2 -2 10559
```

The [archived record](../../data/proof-records.json) names the Lean declaration and source digest. The replay above provides the executable check in this checkout.
<!-- /claim-evidence -->
