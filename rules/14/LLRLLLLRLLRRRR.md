# LLRLLLLRLLRRRR

![Head path of LLRLLLLRLLRRRR over twelve periods and an enlargement of one period](../../images/LLRLLLLRLLRRRR.png)

| From the blank start | Physical moves |
|---|---:|
| First periodic position | 2,743,473,552 |
| First periodic position and incoming heading | 2,743,473,553 |
| First periodic position, heading and read/write event | 2,743,473,554 |
| Least period | 6,244 |

Every 6,244 moves the ant advances **(+12, -12)** in (east, north) coordinates. The orange path is one period. Open and filled circles mark the start and finish of each panel.

**Rule determination. Apparently novel.** No earlier blank-start highway determination for this literal word or its mirror was located in the sources reviewed. [Volunteer rule 15,492 · ID 0](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=15492&fields=895)

**Drawing.** Earlier footprint. **Ordered traversal.** Apparently new traversal. Langton’s Ant Project recorded rule 81,707,899 on 2022-04-10. Its 6,244-move highway covers exactly the same lattice edges. The 6,244-move traversal here has a different turn order. No earlier match for its ordered turns was found in the reviewed sources. [Earlier numbered rule](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=81707899&fields=895) [Shape comparison and scope](../../SHAPES.md)

**Proof.** East-frontier theorem. The earlier Lean result excluded any onset through 2,147,483,648 moves. The first full event above passes the forward-ray check from a blank replay. [Proof records](../../data/proof-records.json) · [Verification method](../../METHODS.md) · [Every departure of one period](../../data/traces/LLRLLLLRLLRRRR.csv)

[Open this rule in the atlas](https://lcww1.github.io/turmite-highway-atlas/#LLRLLLLRLLRRRR) · [Browse the catalogue](../../catalogue/)

<!-- claim-evidence -->
## Check the evidence

Find `LLRLLLLRLLRRRR/highway`, `LLRLLLLRLLRRRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRLLLLRLLRRRR` in the evidence tables.

`python3 tools/evidence.py LLRLLLLRLLRRRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRLLLLRLLRRRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRLLLLRLLRRRR 6244 12 -12 2743473554
```

The [archived record](../../data/proof-records.json) names the Lean declaration and source digest. The replay above provides the executable check in this checkout.
<!-- /claim-evidence -->
