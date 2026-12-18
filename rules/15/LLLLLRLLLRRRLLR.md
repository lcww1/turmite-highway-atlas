# LLLLLRLLLRRRLLR

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLLLRLLLRRRLLR) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/41e24d7dbd0803959f8a.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLLLLRLLLRRRLLR](../../images/LLLLLRLLLRRRLLR.png)

| Quantity | Value |
|---|---:|
| First repeating position | 16,553 |
| Position and incoming heading | 16,554 |
| Full read/write event | 16,557 |
| Least period | 180 |
| Displacement (east, north) | (+2, -2) |

**Previously reported.** Volunteer 20,000 is the literal spelling. All three dated maps assign it to highway 1144. The atlas archived the physical trace in v1.27.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=20000&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L20001) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.27.0/data/fifteen/certificates.csv#L557)

**Drawing and traversal.** 30 edges per shortest spatial repeat. The archived replay of volunteer 38,191 in spatial-replays.csv.gz, decompressed line 603, matches the drawing with a different order. [Comparison source](https://github.com/lcww1/turmite-highway-atlas/blob/v1.27.0/data/shape-review/spatial-replays.csv.gz) [Evidence and scope](../../SOURCES.md#the-154-fifteen-letter-drawings)

The propagation check holds at move 23,220 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLLLLRLLLRRRLLR.csv) · [Onset window and numbered turns](../../data/fifteen/evidence.zip) · [Verification](../../METHODS.md#the-154-fifteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLLLLRLLLRRRLLR/highway`, `LLLLLRLLLRRRLLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLLLRLLLRRRLLR` in the evidence tables.

`python3 tools/evidence.py LLLLLRLLLRRRLLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLLLRLLLRRRLLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLLLRLLLRRRLLR 180 2 -2 16557
```
<!-- /claim-evidence -->
