# LLRLLLLLLLRRRLLL

![Head path of LLRLLLLLLLRRRLLL over twelve periods and an enlargement of one period](../../images/LLRLLLLLLLRRRLLL.png)

| From the blank start | Physical moves |
|---|---:|
| First periodic position | 729 |
| First periodic position and incoming heading | 730 |
| First periodic position, heading and read/write event | 735 |
| Least period | 228 |

Every 228 moves the ant advances **(-2, -2)** in (east, north) coordinates. The orange path is one period. Open and filled circles mark the start and finish of each panel.

**Rule determination. Previously reported.** The volunteer rule map assigns this literal start (or its whole-word mirror) to highway 2,537 by June 2023. [Langton’s Ant Project · rule 58,363, highway 2,537](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=58363&fields=895)

**Drawing.** Earlier rule report. **Ordered traversal.** Earlier rule report. The cited report identifies the same deterministic blank start or a proved opening that fixes its path. This row credits that report for the highway.

**Proof.** East-frontier theorem. The first full event above passes the forward-ray check from a blank replay. [Proof records](../../data/proof-records.json) · [Verification method](../../METHODS.md) · [Every departure of one period](../../data/traces/LLRLLLLLLLRRRLLL.csv)

[Open this rule in the atlas](https://lcww1.github.io/turmite-highway-atlas/#LLRLLLLLLLRRRLLL) · [Browse the catalogue](../../catalogue/)

<!-- claim-evidence -->
## Check the evidence

Find `LLRLLLLLLLRRRLLL/highway`, `LLRLLLLLLLRRRLLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRLLLLLLLRRRLLL` in the evidence tables.

`python3 tools/evidence.py LLRLLLLLLLRRRLLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRLLLLLLLRRRLLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRLLLLLLLRRRLLL 228 -2 -2 735
```

The [archived record](../../data/proof-records.json) names the Lean declaration and source digest. The replay above provides the executable check in this checkout.
<!-- /claim-evidence -->
