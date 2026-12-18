# LLRLLLLLLRLLLR

![Head path of LLRLLLLLLRLLLR over twelve periods and an enlargement of one period](../../images/LLRLLLLLLRLLLR.png)

| From the blank start | Physical moves |
|---|---:|
| First periodic position | 157,439,341 |
| First periodic position and incoming heading | 157,439,342 |
| First periodic position, heading and read/write event | 157,439,355 |
| Least period | 396 |

Every 396 moves the ant advances **(+2, -2)** in (east, north) coordinates. The orange path is one period. Open and filled circles mark the start and finish of each panel.

**Rule determination. Apparently novel.** No earlier blank-start highway determination for this literal word or its mirror was located in the sources reviewed. [Volunteer rule 8,708 · ID 0](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=8708&fields=895)

**Drawing.** Earlier footprint. **Ordered traversal.** Apparently new traversal. Langton’s Ant Project recorded rule 109,126,148 on 2022-09-20. Its 396-move highway covers exactly the same lattice edges. The 396-move traversal here has a different turn order. No earlier match for its ordered turns was found in the reviewed sources. [Earlier numbered rule](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=109126148&fields=895) [Shape comparison and scope](../../SHAPES.md)

**Proof.** East-frontier theorem. The first full event above passes the forward-ray check from a blank replay. [Proof records](../../data/proof-records.json) · [Verification method](../../METHODS.md) · [Every departure of one period](../../data/traces/LLRLLLLLLRLLLR.csv)

[Open this rule in the atlas](https://lcww1.github.io/turmite-highway-atlas/#LLRLLLLLLRLLLR) · [Browse the catalogue](../../catalogue/)

<!-- claim-evidence -->
## Check the evidence

Find `LLRLLLLLLRLLLR/highway`, `LLRLLLLLLRLLLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRLLLLLLRLLLR` in the evidence tables.

`python3 tools/evidence.py LLRLLLLLLRLLLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRLLLLLLRLLLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRLLLLLLRLLLR 396 2 -2 157439355
```

The [archived record](../../data/proof-records.json) names the Lean declaration and source digest. The replay above provides the executable check in this checkout.
<!-- /claim-evidence -->
