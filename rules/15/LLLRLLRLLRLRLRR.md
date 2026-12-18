# LLLRLLRLLRLRLRR

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLRLLRLLRLRLRR) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/41e24d7dbd0803959f8a.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLLRLLRLLRLRLRR](../../images/LLLRLLRLLRLRLRR.png)

| Quantity | Value |
|---|---:|
| First repeating position | 221,025 |
| Position and incoming heading | 221,026 |
| Full read/write event | 221,031 |
| Least period | 164 |
| Displacement (east, north) | (-2, -2) |

**Previously reported.** Volunteer 27,208 is the literal spelling. All three dated maps assign it to highway 1455. The atlas archived the physical trace in v1.27.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=27208&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L27209) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.27.0/data/fifteen/certificates.csv#L479)

**Drawing and traversal.** 30 edges per shortest spatial repeat. The archived replay of volunteer 38,191 in spatial-replays.csv.gz, decompressed line 603, matches the drawing with a different order. [Comparison source](https://github.com/lcww1/turmite-highway-atlas/blob/v1.27.0/data/shape-review/spatial-replays.csv.gz) [Evidence and scope](../../SOURCES.md#the-154-fifteen-letter-drawings)

The propagation check holds at move 336,036 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLLRLLRLLRLRLRR.csv) · [Onset window and numbered turns](../../data/fifteen/evidence.zip) · [Verification](../../METHODS.md#the-154-fifteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLLRLLRLLRLRLRR/highway`, `LLLRLLRLLRLRLRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLRLLRLLRLRLRR` in the evidence tables.

`python3 tools/evidence.py LLLRLLRLLRLRLRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLRLLRLLRLRLRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLRLLRLLRLRLRR 164 -2 -2 221031
```
<!-- /claim-evidence -->
