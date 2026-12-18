# LLLRLLRRLRLLLLR

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLRLLRRLRLLLLR) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/b3a6b516c89742abc096.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLLRLLRRLRLLLLR](../../images/LLLRLLRRLRLLLLR.png)

| Quantity | Value |
|---|---:|
| First repeating position | 27,692,954 |
| Position and incoming heading | 27,692,955 |
| Full read/write event | 27,692,955 |
| Least period | 220 |
| Displacement (east, north) | (-2, -2) |

**Previously reported.** Volunteer 17,096 is the literal spelling. All three dated maps assign it to highway 1017. The atlas archived the physical trace in v1.27.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=17096&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L17097) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.27.0/data/fifteen/certificates.csv#L738)

**Drawing and traversal.** 48 edges per shortest spatial repeat. The archived replay of volunteer 146,161,127 in volunteer-replays.csv.gz, decompressed line 196, matches the drawing with a different order. [Comparison source](https://github.com/lcww1/turmite-highway-atlas/blob/v1.27.0/data/shape-review/volunteer-replays.csv.gz) [Evidence and scope](../../SOURCES.md#the-154-fifteen-letter-drawings)

The propagation check holds at move 27,709,660 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLLRLLRRLRLLLLR.csv) · [Onset window and numbered turns](../../data/fifteen/evidence.zip) · [Verification](../../METHODS.md#the-154-fifteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLLRLLRRLRLLLLR/highway`, `LLLRLLRRLRLLLLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLRLLRRLRLLLLR` in the evidence tables.

`python3 tools/evidence.py LLLRLLRRLRLLLLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLRLLRRLRLLLLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLRLLRRLRLLLLR 220 -2 -2 27692955
```
<!-- /claim-evidence -->
