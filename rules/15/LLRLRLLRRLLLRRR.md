# LLRLRLLRRLLLRRR

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRLRLLRRLLLRRR) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/8da8a6bc361b6a7dddbc.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLRLRLLRRLLLRRR](../../images/LLRLRLLRRLLLRRR.png)

| Quantity | Value |
|---|---:|
| First repeating position | 2,341,509 |
| Position and incoming heading | 2,341,510 |
| Full read/write event | 2,341,622 |
| Least period | 260 |
| Displacement (east, north) | (-2, +2) |

**Previously reported.** Volunteer 29,076 is the literal spelling. All three dated maps assign it to highway 65. The atlas archived the physical trace in v1.27.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=29076&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L29077) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.27.0/data/fifteen/certificates.csv#L854)

**Drawing and traversal.** 58 edges per shortest spatial repeat. The archived replay of volunteer 165,839,393 in volunteer-replays.csv.gz, decompressed line 229, matches the drawing with a different order. [Comparison source](https://github.com/lcww1/turmite-highway-atlas/blob/v1.27.0/data/shape-review/volunteer-replays.csv.gz) [Evidence and scope](../../SOURCES.md#the-154-fifteen-letter-drawings)

The propagation check holds at move 2,396,420 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLRLRLLRRLLLRRR.csv) · [Onset window and numbered turns](../../data/fifteen/evidence.zip) · [Verification](../../METHODS.md#the-154-fifteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLRLRLLRRLLLRRR/highway`, `LLRLRLLRRLLLRRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRLRLLRRLLLRRR` in the evidence tables.

`python3 tools/evidence.py LLRLRLLRRLLLRRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRLRLLRRLLLRRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRLRLLRRLLLRRR 260 -2 2 2341622
```
<!-- /claim-evidence -->
