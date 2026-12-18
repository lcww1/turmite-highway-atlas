# LLLLLLRLLLLRRRR

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLLLLRLLLLRRRR) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/f3c62f5dcb0e97b56575.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLLLLLRLLLLRRRR](../../images/LLLLLLRLLLLRRRR.png)

| Quantity | Value |
|---|---:|
| First repeating position | 10,442,888 |
| Position and incoming heading | 10,442,889 |
| Full read/write event | 10,442,892 |
| Least period | 352 |
| Displacement (east, north) | (-2, -2) |

**Previously reported.** Volunteer 30,784 is the literal spelling. All three dated maps assign it to highway 1604. The atlas archived the physical trace in v1.27.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=30784&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L30785) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.27.0/data/fifteen/certificates.csv#L966)

**Drawing and traversal.** 48 edges per shortest spatial repeat. The archived replay of volunteer 85,939,999 in volunteer-replays.csv.gz, decompressed line 114, matches the drawing with a different order. [Comparison source](https://github.com/lcww1/turmite-highway-atlas/blob/v1.27.0/data/shape-review/volunteer-replays.csv.gz) [Evidence and scope](../../SOURCES.md#the-154-fifteen-letter-drawings)

The propagation check holds at move 10,453,344 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLLLLLRLLLLRRRR.csv) · [Onset window and numbered turns](../../data/fifteen/evidence.zip) · [Verification](../../METHODS.md#the-154-fifteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLLLLLRLLLLRRRR/highway`, `LLLLLLRLLLLRRRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLLLLRLLLLRRRR` in the evidence tables.

`python3 tools/evidence.py LLLLLLRLLLLRRRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLLLLRLLLLRRRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLLLLRLLLLRRRR 352 -2 -2 10442892
```
<!-- /claim-evidence -->
