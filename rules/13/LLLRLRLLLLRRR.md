# LLLRLRLLLLRRR

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLRLRLLLLRRR) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/b83c3b82ac50864d000f.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLLRLRLLLLRRR](../../images/LLLRLRLLLLRRR.png)

| Quantity | Value |
|---|---:|
| First repeating position | 7,453 |
| Position and incoming heading | 7,454 |
| Full read/write event | 7,576 |
| Least period | 148 |
| Displacement (east, north) | (-2, +2) |

**Previously reported.** Volunteer 7,208 is the literal spelling. All three dated maps assign it to highway 126. The atlas archived the physical trace in v1.21.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=7208&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L7209) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.21.0/data/thirteen/certificates.csv#L105)

**Drawing and traversal.** 32 edges per shortest spatial repeat. The archived replay of volunteer 7,848 in spatial-replays.csv.gz, decompressed line 1015, matches the drawing with a different order. [Comparison source](https://github.com/lcww1/turmite-highway-atlas/blob/v1.21.0/data/shape-review/spatial-replays.csv.gz) [Evidence and scope](../../SOURCES.md#the-72-thirteen-letter-drawings)

The propagation check holds at move 9,620 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLLRLRLLLLRRR.csv) · [Onset window and numbered turns](../../data/thirteen/evidence.zip) · [Verification](../../METHODS.md#the-72-thirteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLLRLRLLLLRRR/highway`, `LLLRLRLLLLRRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLRLRLLLLRRR` in the evidence tables.

`python3 tools/evidence.py LLLRLRLLLLRRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLRLRLLLLRRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLRLRLLLLRRR 148 -2 2 7576
```
<!-- /claim-evidence -->
