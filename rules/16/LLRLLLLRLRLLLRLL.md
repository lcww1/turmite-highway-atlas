# LLRLLLLRLRLLLRLL

![Head path of LLRLLLLRLRLLLRLL over twelve periods and an enlargement of one period](../../images/LLRLLLLRLRLLLRLL.png)

| From the blank start | Physical moves |
|---|---:|
| First periodic position | 793,502,677 |
| First periodic position and incoming heading | 793,502,678 |
| First periodic position, heading and read/write event | 793,502,805 |
| Least period | 268 |

Every 268 moves the ant advances **(-2, -2)** in (east, north) coordinates. The orange path is one period. Open and filled circles mark the start and finish of each panel.

**Rule determination. Apparently novel.** No earlier blank-start highway determination for this literal word or its mirror was located in the sources reviewed. [Volunteer rule 56,699 · ID 0](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=56699&fields=895)

**Drawing.** Earlier footprint. **Ordered traversal.** Earlier traversal. Langton’s Ant Project recorded rule 107,356,804 on 2022-09-17. Its certified replay follows the same 268 turns per period, allowing a change of starting step and a mirror. [Earlier numbered rule](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=107356804&fields=895) [Shape comparison and scope](../../SHAPES.md)

**Proof.** East-frontier theorem. The first full event above passes the forward-ray check from a blank replay. [Proof records](../../data/proof-records.json) · [Verification method](../../METHODS.md) · [Every departure of one period](../../data/traces/LLRLLLLRLRLLLRLL.csv)

[Open this rule in the atlas](https://lcww1.github.io/turmite-highway-atlas/#LLRLLLLRLRLLLRLL) · [Browse the catalogue](../../catalogue/)

<!-- claim-evidence -->
## Check the evidence

Find `LLRLLLLRLRLLLRLL/highway`, `LLRLLLLRLRLLLRLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRLLLLRLRLLLRLL` in the evidence tables.

`python3 tools/evidence.py LLRLLLLRLRLLLRLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRLLLLRLRLLLRLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRLLLLRLRLLLRLL 268 -2 -2 793502805
```

The [archived record](../../data/proof-records.json) names the Lean declaration and source digest. The replay above provides the executable check in this checkout.
<!-- /claim-evidence -->
