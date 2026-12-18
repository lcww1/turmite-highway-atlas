# LLLLLRLRRLLRLLR

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLLLRLRRLLRLLR) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/b614a67f273b88154ac9.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLLLLRLRRLLRLLR](../../images/LLLLLRLRRLLRLLR.png)

| Quantity | Value |
|---|---:|
| First repeating position | 244,644 |
| Position and incoming heading | 244,645 |
| Full read/write event | 244,646 |
| Least period | 256 |
| Displacement (east, north) | (+2, +2) |

**Previously reported.** Volunteer 18,848 is the literal spelling. All three dated maps assign it to highway 1097. The atlas archived the physical trace in v1.27.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=18848&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L18849) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.27.0/data/fifteen/certificates.csv#L837)

**Drawing and traversal.** 33 edges per shortest spatial repeat. The archived replay of volunteer 174,127,487 in volunteer-replays.csv.gz, decompressed line 242, matches the drawing with a different order. [Comparison source](https://github.com/lcww1/turmite-highway-atlas/blob/v1.27.0/data/shape-review/volunteer-replays.csv.gz) [Evidence and scope](../../SOURCES.md#the-154-fifteen-letter-drawings)

The propagation check holds at move 262,400 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLLLLRLRRLLRLLR.csv) · [Onset window and numbered turns](../../data/fifteen/evidence.zip) · [Verification](../../METHODS.md#the-154-fifteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLLLLRLRRLLRLLR/highway`, `LLLLLRLRRLLRLLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLLLRLRRLLRLLR` in the evidence tables.

`python3 tools/evidence.py LLLLLRLRRLLRLLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLLLRLRRLLRLLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLLLRLRRLLRLLR 256 2 2 244646
```
<!-- /claim-evidence -->
