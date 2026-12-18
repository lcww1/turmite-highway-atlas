# LLRLLLLRLLRLLRRR

![Head path of LLRLLLLRLLRLLRRR over twelve periods and an enlargement of one period](../../images/LLRLLLLRLLRLLRRR.png)

| From the blank start | Physical moves |
|---|---:|
| First periodic position | 126,542,106 |
| First periodic position and incoming heading | 126,542,107 |
| First periodic position, heading and read/write event | 126,542,108 |
| Least period | 2,788 |

Every 2,788 moves the ant advances **(-8, -8)** in (east, north) coordinates. The orange path is one period. Open and filled circles mark the start and finish of each panel.

**Rule determination. Apparently novel.** No earlier blank-start highway determination for this literal word or its mirror was located in the sources reviewed. [Volunteer rule 58,500 · ID 0](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=58500&fields=895)

**Drawing.** Earlier footprint. **Ordered traversal.** Apparently new in the checked sources. MrCamoga’s rule 505,246,587, recorded on 11 October 2026, covers the same 201 edges per smallest diagonal repeat. It takes two periods of 980 moves to cover the distance this rule covers in 2,788 moves. The period-980 rule first repeats position at move 27,892,664. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=505246587&fields=1023) · [Aligned comparison](../../shapes/74eb28d4998c45a9b509.html#comparison)

**Proof.** East-frontier theorem. The first full event above passes the forward-ray check from a blank replay. [Proof records](../../data/proof-records.json) · [Verification method](../../METHODS.md) · [Every departure of one period](../../data/traces/LLRLLLLRLLRLLRRR.csv)

[Open this rule in the atlas](https://lcww1.github.io/turmite-highway-atlas/#LLRLLLLRLLRLLRRR) · [Browse the catalogue](../../catalogue/)

<!-- claim-evidence -->
## Check the evidence

Find `LLRLLLLRLLRLLRRR/highway`, `LLRLLLLRLLRLLRRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRLLLLRLLRLLRRR` in the evidence tables.

`python3 tools/evidence.py LLRLLLLRLLRLLRRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRLLLLRLLRLLRRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRLLLLRLLRLLRRR 2788 -8 -8 126542108
```

The [archived record](../../data/proof-records.json) names the Lean declaration and source digest. The replay above provides the executable check in this checkout.
<!-- /claim-evidence -->
