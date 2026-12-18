# LLRLRLLLLRLRRR

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRLRLLLLRLRRR) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/201a6021e051a7af7e72.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLRLRLLLLRLRRR](../../images/LLRLRLLLLRLRRR.png)

| Quantity | Value |
|---|---:|
| First repeating position | 2,909,440 |
| Position and incoming heading | 2,909,441 |
| Full read/write event | 2,909,442 |
| Least period | 264 |
| Displacement (east, north) | (+2, -2) |

**Previously reported.** Volunteer 14,868 is the literal spelling. All three dated maps assign it to highway 909. The atlas archived the physical trace in v1.24.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=14868&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L14869) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.24.0/data/fourteen/certificates.csv#L449)

**Drawing and traversal.** 68 edges per shortest spatial repeat. The archived replay of volunteer 61,203,934 in volunteer-replays.csv.gz, decompressed line 82, matches the drawing with a different order. [Comparison source](https://github.com/lcww1/turmite-highway-atlas/blob/v1.24.0/data/shape-review/volunteer-replays.csv.gz) [Evidence and scope](../../SOURCES.md#the-111-fourteen-letter-drawings)

The propagation check holds at move 2,973,960 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLRLRLLLLRLRRR.csv) · [Onset window and numbered turns](../../data/fourteen/evidence.zip) · [Verification](../../METHODS.md#the-111-fourteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLRLRLLLLRLRRR/highway`, `LLRLRLLLLRLRRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRLRLLLLRLRRR` in the evidence tables.

`python3 tools/evidence.py LLRLRLLLLRLRRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRLRLLLLRLRRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRLRLLLLRLRRR 264 2 -2 2909442
```
<!-- /claim-evidence -->
