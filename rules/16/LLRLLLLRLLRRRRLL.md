# LLRLLLLRLLRRRRLL

![Head path of LLRLLLLRLLRRRRLL over twelve periods and an enlargement of one period](../../images/LLRLLLLRLLRRRRLL.png)

| From the blank start | Physical moves |
|---|---:|
| First periodic position | 185,636,413 |
| First periodic position and incoming heading | 185,636,414 |
| First periodic position, heading and read/write event | 185,636,415 |
| Least period | 35,592 |

Every 35,592 moves the ant advances **(-68, -68)** in (east, north) coordinates. The orange path is one period. Open and filled circles mark the start and finish of each panel.

**Rule determination. Apparently novel.** No earlier blank-start highway determination for this literal word or its mirror was located in the sources reviewed. [Volunteer rule 50,043 · ID 0](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=50043&fields=895)

**Drawing.** Earlier footprint. **Ordered traversal.** Apparently new traversal. Langton’s Ant Project recorded rule 478,428,292 on 2026-08-29. Its 35,156-move highway covers exactly the same lattice edges. This rule traverses the drawing in 35,592 moves per period. No earlier match for its ordered turns was found in the reviewed sources. [Earlier numbered rule](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=478428292&fields=895) [Compare both traversals and their exact onsets](https://lcww1.github.io/turmite-highway-atlas/shapes/66a75acc868aee19a25b.html#comparison) · [Shape comparison and scope](../../SHAPES.md)

**Proof.** East-frontier theorem. The first full event above passes the forward-ray check from a blank replay. [Proof records](../../data/proof-records.json) · [Verification method](../../METHODS.md) · [Every departure of one period](../../data/traces/LLRLLLLRLLRRRRLL.csv)

[Open this rule in the atlas](https://lcww1.github.io/turmite-highway-atlas/#LLRLLLLRLLRRRRLL) · [Browse the catalogue](../../catalogue/)

<!-- claim-evidence -->
## Check the evidence

Find `LLRLLLLRLLRRRRLL/highway`, `LLRLLLLRLLRRRRLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRLLLLRLLRRRRLL` in the evidence tables.

`python3 tools/evidence.py LLRLLLLRLLRRRRLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRLLLLRLLRRRRLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRLLLLRLLRRRRLL 35592 -68 -68 185636415
```

The [archived record](../../data/proof-records.json) names the Lean declaration and source digest. The replay above provides the executable check in this checkout.
<!-- /claim-evidence -->
