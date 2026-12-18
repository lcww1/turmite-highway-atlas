# LLLRLLRLLRLRLLLL

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLRLLRLLRLRLLLL) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/461c317cf1fb956acc54.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLLRLLRLLRLRLLLL](../../images/LLLRLLRLLRLRLLLL.png)

| Quantity | Value |
|---|---:|
| First repeating position | 48,265,583 |
| Position and incoming heading | 48,265,584 |
| Full read/write event | 48,265,625 |
| Least period | 236 |
| Displacement (east, north) | (+2, +2) |

**Previously reported.** Volunteer 62,903 is the whole-word mirror. All three dated maps assign it to highway 852. The atlas archived the physical trace in v1.30.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=62903&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L62904) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.30.0/data/sixteen/certificates.csv#L1478)

**Drawing and traversal.** 50 edges per shortest spatial repeat. The archived replay of volunteer 48,686,319 in volunteer-replays.csv.gz, decompressed line 64, matches the drawing with a different order. [Comparison source](https://github.com/lcww1/turmite-highway-atlas/blob/v1.27.0/data/shape-review/volunteer-replays.csv.gz) [Evidence and scope](../../SOURCES.md#the-224-sixteen-letter-drawings)

The propagation check holds at move 48,333,036 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLLRLLRLLRLRLLLL.csv) · [Onset window and numbered turns](../../data/sixteen/evidence.zip) · [Verification](../../METHODS.md#the-224-sixteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLLRLLRLLRLRLLLL/highway`, `LLLRLLRLLRLRLLLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLRLLRLLRLRLLLL` in the evidence tables.

`python3 tools/evidence.py LLLRLLRLLRLRLLLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLRLLRLLRLRLLLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLRLLRLLRLRLLLL 236 2 2 48265625
```
<!-- /claim-evidence -->
