# LLRLLLLRLRL

![Head path of LLRLLLLRLRL over twelve periods and an enlargement of one period](../../images/LLRLLLLRLRL.png)

| From the blank start | Physical moves |
|---|---:|
| First periodic position | 2,128,371,475 |
| First periodic position and incoming heading | 2,128,371,476 |
| First periodic position, heading and read/write event | 2,128,371,487 |
| Least period | 332 |

Every 332 moves the ant advances **(-2, +2)** in (east, north) coordinates. The orange path is one period. Open and filled circles mark the start and finish of each panel.

**Rule determination. Apparently novel.** No earlier blank-start highway determination for this literal word or its mirror was located in the sources reviewed. [Volunteer rule 1,403 · ID 0](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=1403&fields=895)

**Drawing.** Earlier footprint. **Ordered traversal.** Earlier traversal. Langton’s Ant Project recorded rule 38,412,932 on 2021-12-27. Its certified replay follows the same 332 turns per period, allowing a change of starting step and a mirror. [Earlier numbered rule](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=38412932&fields=895) [Shape comparison and scope](../../SHAPES.md)

**Proof.** East-frontier theorem. The earlier Lean result excluded any onset through 1,073,741,824 moves. The first full event above passes the forward-ray check from a blank replay. [Proof records](../../data/proof-records.json) · [Verification method](../../METHODS.md) · [Every departure of one period](../../data/traces/LLRLLLLRLRL.csv)

[Open this rule in the atlas](https://lcww1.github.io/turmite-highway-atlas/#LLRLLLLRLRL) · [Browse the catalogue](../../catalogue/)

<!-- claim-evidence -->
## Check the evidence

Find `LLRLLLLRLRL/highway`, `LLRLLLLRLRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRLLLLRLRL` in the evidence tables.

`python3 tools/evidence.py LLRLLLLRLRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRLLLLRLRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRLLLLRLRL 332 -2 2 2128371487
```

The [archived record](../../data/proof-records.json) names the Lean declaration and source digest. The replay above provides the executable check in this checkout.
<!-- /claim-evidence -->
