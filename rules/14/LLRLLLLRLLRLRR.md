# LLRLLLLRLLRLRR

![Head path of LLRLLLLRLLRLRR over twelve periods and an enlargement of one period](../../images/LLRLLLLRLLRLRR.png)

| From the blank start | Physical moves |
|---|---:|
| First periodic position | 3,250,032,716 |
| First periodic position and incoming heading | 3,250,032,717 |
| First periodic position, heading and read/write event | 3,250,033,458 |
| Least period | 1,888 |

Every 1,888 moves the ant advances **(-10, +10)** in (east, north) coordinates. The orange path is one period. Open and filled circles mark the start and finish of each panel.

**Rule determination. Apparently novel.** No earlier blank-start highway determination for this literal word or its mirror was located in the sources reviewed. [Volunteer rule 13,444 · ID 0](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=13444&fields=895)

**Drawing.** Earlier footprint. **Ordered traversal.** Earlier traversal. Langton’s Ant Project recorded rule 295,619,451 on 2024-10-12. Its certified replay follows the same 1,888 turns per period, allowing a change of starting step and a mirror. [Earlier numbered rule](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=295619451&fields=895) [Shape comparison and scope](../../SHAPES.md)

**Proof.** East-frontier theorem. The earlier Lean result excluded any onset through 2,147,483,648 moves. The first full event above passes the forward-ray check from a blank replay. [Proof records](../../data/proof-records.json) · [Verification method](../../METHODS.md) · [Every departure of one period](../../data/traces/LLRLLLLRLLRLRR.csv)

[Open this rule in the atlas](https://lcww1.github.io/turmite-highway-atlas/#LLRLLLLRLLRLRR) · [Browse the catalogue](../../catalogue/)

<!-- claim-evidence -->
## Check the evidence

Find `LLRLLLLRLLRLRR/highway`, `LLRLLLLRLLRLRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRLLLLRLLRLRR` in the evidence tables.

`python3 tools/evidence.py LLRLLLLRLLRLRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRLLLLRLLRLRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRLLLLRLLRLRR 1888 -10 10 3250033458
```

The [archived record](../../data/proof-records.json) names the Lean declaration and source digest. The replay above provides the executable check in this checkout.
<!-- /claim-evidence -->
