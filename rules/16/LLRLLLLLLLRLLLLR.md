# LLRLLLLLLLRLLLLR

![Head path of LLRLLLLLLLRLLLLR over twelve periods and an enlargement of one period](../../images/LLRLLLLLLLRLLLLR.png)

| From the blank start | Physical moves |
|---|---:|
| First periodic position | 3,724,104,882 |
| First periodic position and incoming heading | 3,724,104,883 |
| First periodic position, heading and read/write event | 3,724,105,202 |
| Least period | 440 |

Every 440 moves the ant advances **(+2, -2)** in (east, north) coordinates. The orange path is one period. Open and filled circles mark the start and finish of each panel.

**Rule determination. Apparently novel.** No earlier blank-start highway determination for this literal word or its mirror was located in the sources reviewed. [Volunteer rule 33,796 · ID 0](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=33796&fields=895)

**Drawing.** Earlier footprint. **Ordered traversal.** Apparently new traversal. Langton’s Ant Project recorded rule 3,530,107 on 2020-05-29. Its 332-move highway covers exactly the same lattice edges. This rule traverses the drawing in 440 moves per period. No earlier match for its ordered turns was found in the reviewed sources. [Earlier numbered rule](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=3530107&fields=895) [Shape comparison and scope](../../SHAPES.md)

**Proof.** East-frontier theorem. The earlier Lean result excluded any onset through 2,147,483,648 moves. The first full event above passes the forward-ray check from a blank replay. [Proof records](../../data/proof-records.json) · [Verification method](../../METHODS.md) · [Every departure of one period](../../data/traces/LLRLLLLLLLRLLLLR.csv)

[Open this rule in the atlas](https://lcww1.github.io/turmite-highway-atlas/#LLRLLLLLLLRLLLLR) · [Browse the catalogue](../../catalogue/)

<!-- claim-evidence -->
## Check the evidence

Find `LLRLLLLLLLRLLLLR/highway`, `LLRLLLLLLLRLLLLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRLLLLLLLRLLLLR` in the evidence tables.

`python3 tools/evidence.py LLRLLLLLLLRLLLLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRLLLLLLLRLLLLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRLLLLLLLRLLLLR 440 2 -2 3724105202
```

The [archived record](../../data/proof-records.json) names the Lean declaration and source digest. The replay above provides the executable check in this checkout.
<!-- /claim-evidence -->
