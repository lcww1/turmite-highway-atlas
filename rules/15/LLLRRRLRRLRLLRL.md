# LLLRRRLRRLRLLRL

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLRRRLRRLRLLRL) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/f3c62f5dcb0e97b56575.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLLRRRLRRLRLLRL](../../images/LLLRRRLRRLRLLRL.png)

| Quantity | Value |
|---|---:|
| First repeating position | 80,972,419 |
| Position and incoming heading | 80,972,420 |
| Full read/write event | 80,972,420 |
| Least period | 248 |
| Displacement (east, north) | (-2, +2) |

**Previously reported.** Volunteer 23,111 is the whole-word mirror. All three dated maps assign it to highway 1286. The atlas archived the physical trace in v1.27.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=23111&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L23112) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.27.0/data/fifteen/certificates.csv#L830)

**Drawing and traversal.** 48 edges per shortest spatial repeat. The archived replay of volunteer 85,939,999 in volunteer-replays.csv.gz, decompressed line 114, matches the drawing with a different order. [Comparison source](https://github.com/lcww1/turmite-highway-atlas/blob/v1.27.0/data/shape-review/volunteer-replays.csv.gz) [Evidence and scope](../../SOURCES.md#the-154-fifteen-letter-drawings)

The propagation check holds at move 81,010,936 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLLRRRLRRLRLLRL.csv) · [Onset window and numbered turns](../../data/fifteen/evidence.zip) · [Verification](../../METHODS.md#the-154-fifteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLLRRRLRRLRLLRL/highway`, `LLLRRRLRRLRLLRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLRRRLRRLRLLRL` in the evidence tables.

`python3 tools/evidence.py LLLRRRLRRLRLLRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLRRRLRRLRLLRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLRRRLRRLRLLRL 248 -2 2 80972420
```
<!-- /claim-evidence -->
