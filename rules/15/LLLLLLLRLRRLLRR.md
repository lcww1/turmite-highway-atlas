# LLLLLLLRLRRLLRR

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLLLLLRLRRLLRR) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/978cb3150a44ec5232a4.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLLLLLLRLRRLLRR](../../images/LLLLLLLRLRRLLRR.png)

| Quantity | Value |
|---|---:|
| First repeating position | 290,526 |
| Position and incoming heading | 290,527 |
| Full read/write event | 290,618 |
| Least period | 272 |
| Displacement (east, north) | (-2, +2) |

**Previously reported.** Volunteer 26,240 is the literal spelling. All three dated maps assign it to highway 1409. The atlas archived the physical trace in v1.27.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=26240&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L26241) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.27.0/data/fifteen/certificates.csv#L882)

**Drawing and traversal.** 34 edges per shortest spatial repeat. The archived replay of volunteer 217,105,600 in volunteer-replays.csv.gz, decompressed line 307, matches the drawing with a different order. [Comparison source](https://github.com/lcww1/turmite-highway-atlas/blob/v1.27.0/data/shape-review/volunteer-replays.csv.gz) [Evidence and scope](../../SOURCES.md#the-154-fifteen-letter-drawings)

The propagation check holds at move 557,328 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLLLLLLRLRRLLRR.csv) · [Onset window and numbered turns](../../data/fifteen/evidence.zip) · [Verification](../../METHODS.md#the-154-fifteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLLLLLLRLRRLLRR/highway`, `LLLLLLLRLRRLLRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLLLLLRLRRLLRR` in the evidence tables.

`python3 tools/evidence.py LLLLLLLRLRRLLRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLLLLLRLRRLLRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLLLLLRLRRLLRR 272 -2 2 290618
```
<!-- /claim-evidence -->
