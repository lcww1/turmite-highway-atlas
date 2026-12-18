# LLLRLLRRLRLLRRR

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLRLLRRLRLLRRR) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/c1594fa5b66af806764f.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLLRLLRRLRLLRRR](../../images/LLLRLLRRLRLLRRR.png)

| Quantity | Value |
|---|---:|
| First repeating position | 27,070,842 |
| Position and incoming heading | 27,070,843 |
| Full read/write event | 27,070,843 |
| Least period | 360 |
| Displacement (east, north) | (-2, +2) |

**Previously reported.** Volunteer 29,384 is the literal spelling. All three dated maps assign it to highway 1553. The atlas archived the physical trace in v1.27.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=29384&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L29385) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.27.0/data/fifteen/certificates.csv#L972)

**Drawing and traversal.** 82 edges per shortest spatial repeat. The archived replay of volunteer 239,705,067 in volunteer-replays.csv.gz, decompressed line 330, matches the drawing with a different order. [Comparison source](https://github.com/lcww1/turmite-highway-atlas/blob/v1.27.0/data/shape-review/volunteer-replays.csv.gz) [Evidence and scope](../../SOURCES.md#the-154-fifteen-letter-drawings)

The propagation check holds at move 27,279,720 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLLRLLRRLRLLRRR.csv) · [Onset window and numbered turns](../../data/fifteen/evidence.zip) · [Verification](../../METHODS.md#the-154-fifteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLLRLLRRLRLLRRR/highway`, `LLLRLLRRLRLLRRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLRLLRRLRLLRRR` in the evidence tables.

`python3 tools/evidence.py LLLRLLRRLRLLRRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLRLLRRLRLLRRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLRLLRRLRLLRRR 360 -2 2 27070843
```
<!-- /claim-evidence -->
