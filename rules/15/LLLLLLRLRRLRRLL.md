# LLLLLLRLRRLRRLL

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLLLLRLRRLRRLL) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/978cb3150a44ec5232a4.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLLLLLRLRRLRRLL](../../images/LLLLLLRLRRLRRLL.png)

| Quantity | Value |
|---|---:|
| First repeating position | 92,548,044 |
| Position and incoming heading | 92,548,045 |
| Full read/write event | 92,548,045 |
| Least period | 300 |
| Displacement (east, north) | (-2, +2) |

**Previously reported.** Volunteer 25,791 is the whole-word mirror. All three dated maps assign it to highway 1400. The atlas archived the physical trace in v1.27.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=25791&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L25792) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.27.0/data/fifteen/certificates.csv#L919)

**Drawing and traversal.** 34 edges per shortest spatial repeat. The archived replay of volunteer 217,105,600 in volunteer-replays.csv.gz, decompressed line 307, matches the drawing with a different order. [Comparison source](https://github.com/lcww1/turmite-highway-atlas/blob/v1.27.0/data/shape-review/volunteer-replays.csv.gz) [Evidence and scope](../../SOURCES.md#the-154-fifteen-letter-drawings)

The propagation check holds at move 92,774,700 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLLLLLRLRRLRRLL.csv) · [Onset window and numbered turns](../../data/fifteen/evidence.zip) · [Verification](../../METHODS.md#the-154-fifteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLLLLLRLRRLRRLL/highway`, `LLLLLLRLRRLRRLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLLLLRLRRLRRLL` in the evidence tables.

`python3 tools/evidence.py LLLLLLRLRRLRRLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLLLLRLRRLRRLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLLLLRLRRLRRLL 300 -2 2 92548045
```
<!-- /claim-evidence -->
