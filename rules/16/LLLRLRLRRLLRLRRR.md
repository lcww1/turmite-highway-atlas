# LLLRLRLRRLLRLRRR

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLRLRLRRLLRLRRR) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/c6c7fab73296632e5484.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLLRLRLRRLLRLRRR](../../images/LLLRLRLRRLLRLRRR.png)

| Quantity | Value |
|---|---:|
| First repeating position | 16,818,169 |
| Position and incoming heading | 16,818,170 |
| Full read/write event | 16,818,170 |
| Least period | 264 |
| Displacement (east, north) | (-2, +2) |

**Previously reported.** Volunteer 59,816 is the literal spelling. All three dated maps assign it to highway 2578. The atlas archived the physical trace in v1.30.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=59816&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L59817) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.30.0/data/sixteen/certificates.csv#L1608)

**Drawing and traversal.** 56 edges per shortest spatial repeat. The archived replay of volunteer 52,000 in spatial-replays.csv.gz, decompressed line 848, matches the drawing with a different order. [Comparison source](https://github.com/lcww1/turmite-highway-atlas/blob/v1.27.0/data/shape-review/spatial-replays.csv.gz) [Evidence and scope](../../SOURCES.md#the-224-sixteen-letter-drawings)

The propagation check holds at move 17,031,432 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLLRLRLRRLLRLRRR.csv) · [Onset window and numbered turns](../../data/sixteen/evidence.zip) · [Verification](../../METHODS.md#the-224-sixteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLLRLRLRRLLRLRRR/highway`, `LLLRLRLRRLLRLRRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLRLRLRRLLRLRRR` in the evidence tables.

`python3 tools/evidence.py LLLRLRLRRLLRLRRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLRLRLRRLLRLRRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLRLRLRRLLRLRRR 264 -2 2 16818170
```
<!-- /claim-evidence -->
