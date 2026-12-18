# LLRRLLRRRLRL

![Twelve periods of the period-118 highway and an enlargement of one period](../../images/LLRRLLRRRLRL.png)

| From the blank start | Physical moves |
|---|---:|
| First periodic position | 38,953,220 |
| First periodic position and incoming heading | 38,953,221 |
| First periodic position, heading and read/write event | 38,957,563 |
| Least period | 118 |

Every 118 moves the ant advances **(-1, +1)** in (east, north) coordinates.

The position repeats 4,343 moves before the full event. The last failing lag-118 read is at move 38,957,562: the two poses agree after translation, but the read colours are 1 and 0. Both colours turn left for this atlas word. They turn right for McNamara’s mirrored word. The same cell is the rectangle-strip obstruction discussed in the source.

**Rule determination. Previously reported.** The [Langton’s Ant Project entry](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=2611&fields=895) assigns this word to highway 245. [McNamara’s evidence](https://github.com/timClicks/turmite-autoresearch/pull/46) is for the whole-word mirror, `RRLLRRLLLRLR`. Neither the drawing nor the ordered traversal is claimed to be new.

Tim McNamara (timClicks) contributed this card, its exact-onset measurements, illustration and period trace. [Atlas PR #1](https://github.com/lcww1/turmite-highway-atlas/pull/1)

**Proof.** The [atlas replay checker](../../METHODS.md) verifies continuation from the full-event onset, tests the least period and recovers all three onsets. [Proof records](../../data/proof-records.json) · [Every departure of one period](../../data/traces/LLRRLLRRRLRL.csv).

```sh
./replay LLRRLLRRRLRL 118 -1 1 38957563 > period.csv
```

[Open this rule in the atlas](https://lcww1.github.io/turmite-highway-atlas/#LLRRLLRRRLRL) · [Browse the catalogue](../../catalogue/)

<!-- claim-evidence -->
## Check the evidence

Find `LLRRLLRRRLRL/highway`, `LLRRLLRRRLRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRRLLRRRLRL` in the evidence tables.

`python3 tools/evidence.py LLRRLLRRRLRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRRLLRRRLRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRRLLRRRLRL 118 -1 1 38957563
```
<!-- /claim-evidence -->
