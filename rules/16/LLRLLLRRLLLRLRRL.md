# LLRLLLRRLLLRLRRL

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRLLLRRLLLRLRRL) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/95fb1d09e6508bac03f1.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLRLLLRRLLLRLRRL](../../images/LLRLLLRRLLLRLRRL.png)

| Quantity | Value |
|---|---:|
| First repeating position | 141,561 |
| Position and incoming heading | 141,562 |
| Full read/write event | 141,563 |
| Least period | 292 |
| Displacement (east, north) | (-2, -2) |

**Previously reported.** Volunteer 38,715 is the whole-word mirror. All three dated maps assign it to highway 1912. The atlas archived the physical trace in v1.30.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=38715&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L38716) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.30.0/data/sixteen/certificates.csv#L1680)

**Drawing and traversal.** 58 edges per shortest spatial repeat. The archived replay of volunteer 6,876,987 in volunteer-replays.csv.gz, decompressed line 10, matches the drawing with a different order. [Comparison source](https://github.com/lcww1/turmite-highway-atlas/blob/v1.27.0/data/shape-review/volunteer-replays.csv.gz) [Evidence and scope](../../SOURCES.md#the-224-sixteen-letter-drawings)

The propagation check holds at move 149,796 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLRLLLRRLLLRLRRL.csv) · [Onset window and numbered turns](../../data/sixteen/evidence.zip) · [Verification](../../METHODS.md#the-224-sixteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLRLLLRRLLLRLRRL/highway`, `LLRLLLRRLLLRLRRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRLLLRRLLLRLRRL` in the evidence tables.

`python3 tools/evidence.py LLRLLLRRLLLRLRRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRLLLRRLLLRLRRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRLLLRRLLLRLRRL 292 -2 -2 141563
```
<!-- /claim-evidence -->
