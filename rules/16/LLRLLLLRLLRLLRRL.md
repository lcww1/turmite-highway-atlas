# LLRLLLLRLLRLLRRL

![Head path of LLRLLLLRLLRLLRRL over twelve periods and an enlargement of one period](../../images/LLRLLLLRLLRLLRRL.png)

| From the blank start | Physical moves |
|---|---:|
| First periodic position | 544,480,524 |
| First periodic position and incoming heading | 544,480,525 |
| First periodic position, heading and read/write event | 544,480,525 |
| Least period | 228 |

Every 228 moves the ant advances **(+2, -2)** in (east, north) coordinates. The orange path is one period. Open and filled circles mark the start and finish of each panel.

**Rule determination. Apparently novel.** No earlier blank-start highway determination for this literal word or its mirror was located in the sources reviewed. [Volunteer rule 39,803 · ID 0](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=39803&fields=895)

**Drawing.** Earlier footprint. **Ordered traversal.** Earlier traversal. Langton’s Ant Project recorded rule 1,598,596 on 2020-05-17. Its certified replay follows the same 228 turns per period, allowing a change of starting step and a mirror. [Earlier numbered rule](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=1598596&fields=895) [Shape comparison and scope](../../SHAPES.md)

**Proof.** East-frontier theorem. The first full event above passes the forward-ray check from a blank replay. [Proof records](../../data/proof-records.json) · [Verification method](../../METHODS.md) · [Every departure of one period](../../data/traces/LLRLLLLRLLRLLRRL.csv)

[Open this rule in the atlas](https://lcww1.github.io/turmite-highway-atlas/#LLRLLLLRLLRLLRRL) · [Browse the catalogue](../../catalogue/)

<!-- claim-evidence -->
## Check the evidence

Find `LLRLLLLRLLRLLRRL/highway`, `LLRLLLLRLLRLLRRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRLLLLRLLRLLRRL` in the evidence tables.

`python3 tools/evidence.py LLRLLLLRLLRLLRRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRLLLLRLLRLLRRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRLLLLRLLRLLRRL 228 2 -2 544480525
```

The [archived record](../../data/proof-records.json) names the Lean declaration and source digest. The replay above provides the executable check in this checkout.
<!-- /claim-evidence -->
