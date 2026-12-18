# LLLRLRRRLRLRRLR

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLRLRRRLRLRRLR) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/6980cf55074b92cd562c.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLLRLRRRLRLRRLR](../../images/LLLRLRRRLRLRRLR.png)

| Quantity | Value |
|---|---:|
| First repeating position | 522,682 |
| Position and incoming heading | 522,683 |
| Full read/write event | 522,688 |
| Least period | 228 |
| Displacement (east, north) | (+2, +2) |

**Previously reported.** Volunteer 23,272 is the literal spelling. All three dated maps assign it to highway 845. The atlas archived the physical trace in v1.27.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=23272&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L23273) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.27.0/data/fifteen/certificates.csv#L770)

**Drawing and traversal.** 46 edges per shortest spatial repeat. The archived replay of volunteer 4,948,224 in volunteer-replays.csv.gz, decompressed line 1521, matches the drawing with a different order. [Comparison source](https://github.com/lcww1/turmite-highway-atlas/blob/v1.27.0/data/shape-review/volunteer-replays.csv.gz) [Evidence and scope](../../SOURCES.md#the-154-fifteen-letter-drawings)

The propagation check holds at move 700,644 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLLRLRRRLRLRRLR.csv) · [Onset window and numbered turns](../../data/fifteen/evidence.zip) · [Verification](../../METHODS.md#the-154-fifteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLLRLRRRLRLRRLR/highway`, `LLLRLRRRLRLRRLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLRLRRRLRLRRLR` in the evidence tables.

`python3 tools/evidence.py LLLRLRRRLRLRRLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLRLRRRLRLRRLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLRLRRRLRLRRLR 228 2 2 522688
```
<!-- /claim-evidence -->
