# LRRLRLLRLRLRL

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRRLRLLRLRLRL) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/85f244273a86a564b2f4.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LRRLRLLRLRLRL](../../images/LRRLRLLRLRLRL.png)

| Quantity | Value |
|---|---:|
| First repeating position | 277,095 |
| Position and incoming heading | 277,096 |
| Full read/write event | 277,096 |
| Least period | 156 |
| Displacement (east, north) | (-2, -2) |

**Previously reported.** Volunteer 5,481 is the whole-word mirror. All three dated maps assign it to highway 412. The atlas archived the physical trace in v1.21.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=5481&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L5482) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.21.0/data/thirteen/certificates.csv#L116)

**Drawing and traversal.** 42 edges per shortest spatial repeat. The archived replay of volunteer 159,760,031 in volunteer-replays.csv.gz, decompressed line 223, matches the drawing with a different order. [Comparison source](https://github.com/lcww1/turmite-highway-atlas/blob/v1.21.0/data/shape-review/volunteer-replays.csv.gz) [Evidence and scope](../../SOURCES.md#the-72-thirteen-letter-drawings)

The propagation check holds at move 319,644 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LRRLRLLRLRLRL.csv) · [Onset window and numbered turns](../../data/thirteen/evidence.zip) · [Verification](../../METHODS.md#the-72-thirteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LRRLRLLRLRLRL/highway`, `LRRLRLLRLRLRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRRLRLLRLRLRL` in the evidence tables.

`python3 tools/evidence.py LRRLRLLRLRLRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRRLRLLRLRLRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRRLRLLRLRLRL 156 -2 -2 277096
```
<!-- /claim-evidence -->
