# LLLLRRRLLRRRRRL

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLLRRRLLRRRRRL) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/63c75302bd763cf9320b.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLLLRRRLLRRRRRL](../../images/LLLLRRRLLRRRRRL.png)

| Quantity | Value |
|---|---:|
| First repeating position | 62,791,694 |
| Position and incoming heading | 62,791,695 |
| Full read/write event | 62,791,696 |
| Least period | 326 |
| Displacement (east, north) | (+1, -1) |

**Previously reported.** Volunteer 16,783 is the whole-word mirror. All three dated maps assign it to highway 1013. The atlas archived the physical trace in v1.27.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=16783&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L16784) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.27.0/data/fifteen/certificates.csv#L943)

**Drawing and traversal.** 56 edges per shortest spatial repeat. The archived replay of volunteer 326,016,931 in spatial-replays.csv.gz, decompressed line 488, matches the drawing with a different order. [Comparison source](https://github.com/lcww1/turmite-highway-atlas/blob/v1.27.0/data/shape-review/spatial-replays.csv.gz) [Evidence and scope](../../SOURCES.md#the-154-fifteen-letter-drawings)

The propagation check holds at move 63,426,886 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLLLRRRLLRRRRRL.csv) · [Onset window and numbered turns](../../data/fifteen/evidence.zip) · [Verification](../../METHODS.md#the-154-fifteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLLLRRRLLRRRRRL/highway`, `LLLLRRRLLRRRRRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLLRRRLLRRRRRL` in the evidence tables.

`python3 tools/evidence.py LLLLRRRLLRRRRRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLLRRRLLRRRRRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLLRRRLLRRRRRL 326 1 -1 62791696
```
<!-- /claim-evidence -->
