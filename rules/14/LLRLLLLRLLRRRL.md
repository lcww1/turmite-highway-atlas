# LLRLLLLRLLRRRL

![Head path of LLRLLLLRLLRRRL over twelve periods and an enlargement of one period](../../images/LLRLLLLRLLRRRL.png)

| From the blank start | Physical moves |
|---|---:|
| First periodic position | 2,459,154,390 |
| First periodic position and incoming heading | 2,459,154,391 |
| First periodic position, heading and read/write event | 2,459,154,392 |
| Least period | 500 |

Every 500 moves the ant advances **(+2, +2)** in (east, north) coordinates. The orange path is one period. Open and filled circles mark the start and finish of each panel.

**Rule determination. Apparently novel.** No earlier blank-start highway determination for this literal word or its mirror was located in the sources reviewed. [Volunteer rule 9,083 · ID 0](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=9083&fields=895)

**Drawing.** Earlier footprint. **Ordered traversal.** Apparently new traversal. Langton’s Ant Project recorded rule 299,492,219 on 2024-10-30. Its 500-move highway covers exactly the same lattice edges. The 500-move traversal here has a different turn order. No earlier match for its ordered turns was found in the reviewed sources. [Earlier numbered rule](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=299492219&fields=895) [Shape comparison and scope](../../SHAPES.md)

**Proof.** East-frontier theorem. The earlier Lean result excluded any onset through 2,147,483,648 moves. The first full event above passes the forward-ray check from a blank replay. [Proof records](../../data/proof-records.json) · [Verification method](../../METHODS.md) · [Every departure of one period](../../data/traces/LLRLLLLRLLRRRL.csv)

[Open this rule in the atlas](https://lcww1.github.io/turmite-highway-atlas/#LLRLLLLRLLRRRL) · [Browse the catalogue](../../catalogue/)

<!-- claim-evidence -->
## Check the evidence

Find `LLRLLLLRLLRRRL/highway`, `LLRLLLLRLLRRRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRLLLLRLLRRRL` in the evidence tables.

`python3 tools/evidence.py LLRLLLLRLLRRRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRLLLLRLLRRRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRLLLLRLLRRRL 500 2 2 2459154392
```

The [archived record](../../data/proof-records.json) names the Lean declaration and source digest. The replay above provides the executable check in this checkout.
<!-- /claim-evidence -->
