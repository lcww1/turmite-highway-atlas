# LLLLRLLRRLRLL

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLLRLLRRLRLL) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/0766bbab8ce7f45c4fed.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLLLRLLRRLRLL](../../images/LLLLRLLRRLRLL.png)

| Quantity | Value |
|---|---:|
| First repeating position | 1,116 |
| Position and incoming heading | 1,117 |
| Full read/write event | 1,155 |
| Least period | 296 |
| Displacement (east, north) | (-2, -2) |

**Previously reported.** Volunteer 6,767 is the whole-word mirror. All three dated maps assign it to highway 480. The atlas archived the physical trace in v1.21.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=6767&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L6768) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.21.0/data/thirteen/certificates.csv#L239)

**Drawing and traversal.** 55 edges per shortest spatial repeat. The archived replay of volunteer 50,576 in spatial-replays.csv.gz, decompressed line 828, matches the drawing with a different order. [Comparison source](https://github.com/lcww1/turmite-highway-atlas/blob/v1.21.0/data/shape-review/spatial-replays.csv.gz) [Evidence and scope](../../SOURCES.md#the-72-thirteen-letter-drawings)

The propagation check holds at move 1,480 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLLLRLLRRLRLL.csv) · [Onset window and numbered turns](../../data/thirteen/evidence.zip) · [Verification](../../METHODS.md#the-72-thirteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLLLRLLRRLRLL/highway`, `LLLLRLLRRLRLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLLRLLRRLRLL` in the evidence tables.

`python3 tools/evidence.py LLLLRLLRRLRLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLLRLLRRLRLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLLRLLRRLRLL 296 -2 -2 1155
```
<!-- /claim-evidence -->
