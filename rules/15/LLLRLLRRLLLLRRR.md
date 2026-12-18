# LLLRLLRRLLLLRRR

![Head path of LLLRLLRRLLLLRRR over twelve periods and an enlargement of one period](../../images/LLLRLLRRLLLLRRR.png)

| From the blank start | Physical moves |
|---|---:|
| First periodic position | 62,357,191 |
| First periodic position and incoming heading | 62,357,192 |
| First periodic position, heading and read/write event | 62,357,192 |
| Least period | 124 |

Every 124 moves the ant advances **(+2, -2)** in (east, north) coordinates. The orange path is one period. Open and filled circles mark the start and finish of each panel.

**Rule determination. Apparently novel.** No earlier blank-start highway determination for this literal word or its mirror was located in the sources reviewed. [Volunteer rule 28,872 · ID 0](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=28872&fields=895)

**Drawing.** Earlier footprint. **Ordered traversal.** Earlier traversal. Langton’s Ant Project recorded rule 12,488 on 2019-04-22. Its certified replay follows the same 124 turns per period, allowing a change of starting step and a mirror. [Earlier numbered rule](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=12488&fields=895) [Shape comparison and scope](../../SHAPES.md)

**Proof.** Survey certificate. The first full event above passes the forward-ray check from a blank replay. [Proof records](../../data/proof-records.json) · [Verification method](../../METHODS.md) · [Every departure of one period](../../data/traces/LLLRLLRRLLLLRRR.csv)

[Open this rule in the atlas](https://lcww1.github.io/turmite-highway-atlas/#LLLRLLRRLLLLRRR) · [Browse the catalogue](../../catalogue/)

<!-- claim-evidence -->
## Check the evidence

Find `LLLRLLRRLLLLRRR/highway`, `LLLRLLRRLLLLRRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLRLLRRLLLLRRR` in the evidence tables.

`python3 tools/evidence.py LLLRLLRRLLLLRRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLRLLRRLLLLRRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLRLLRRLLLLRRR 124 2 -2 62357192
```
<!-- /claim-evidence -->
