# LLLRLLRLLRLRL

![Head path of LLLRLLRLLRLRL over twelve periods and an enlargement of one period](../../images/LLLRLLRLLRLRL.png)

| From the blank start | Physical moves |
|---|---:|
| First periodic position | 434,488,511 |
| First periodic position and incoming heading | 434,488,512 |
| First periodic position, heading and read/write event | 434,488,788 |
| Least period | 292 |

Every 292 moves the ant advances **(-2, +2)** in (east, north) coordinates. The orange path is one period. Open and filled circles mark the start and finish of each panel.

**Rule determination. Apparently novel.** No earlier blank-start highway determination for this literal word or its mirror was located in the sources reviewed. [Volunteer rule 5,559 · ID 0](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=5559&fields=895)

**Drawing.** Earlier footprint. **Ordered traversal.** Earlier traversal. Langton’s Ant Project recorded rule 87,487,927 on 2022-05-19. Its certified replay follows the same 292 turns per period, allowing a change of starting step and a mirror. [Earlier numbered rule](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=87487927&fields=895) [Shape comparison and scope](../../SHAPES.md)

**Proof.** Survey certificate. The first full event above passes the forward-ray check from a blank replay. [Proof records](../../data/proof-records.json) · [Verification method](../../METHODS.md) · [Every departure of one period](../../data/traces/LLLRLLRLLRLRL.csv)

[Open this rule in the atlas](https://lcww1.github.io/turmite-highway-atlas/#LLLRLLRLLRLRL) · [Browse the catalogue](../../catalogue/)

<!-- claim-evidence -->
## Check the evidence

Find `LLLRLLRLLRLRL/highway`, `LLLRLLRLLRLRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLRLLRLLRLRL` in the evidence tables.

`python3 tools/evidence.py LLLRLLRLLRLRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLRLLRLLRLRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLRLLRLLRLRL 292 -2 2 434488788
```
<!-- /claim-evidence -->
