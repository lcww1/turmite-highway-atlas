# LRLRRRRRLLLRRRR

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLRRRRRLLLRRRR) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/b81844178fa4ce77ee5d.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LRLRRRRRLLLRRRR](../../images/LRLRRRRRLLLRRRR.png)

| Quantity | Value |
|---|---:|
| First repeating position | 77,535 |
| Position and incoming heading | 77,536 |
| Full read/write event | 77,554 |
| Least period | 348 |
| Displacement (east, north) | (-2, -2) |

**Previously reported.** Volunteer 30,970 is the literal spelling. All three dated maps assign it to highway 1616. The atlas archived the physical trace in v1.27.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=30970&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L30971) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.27.0/data/fifteen/certificates.csv#L963)

**Drawing and traversal.** 51 edges per shortest spatial repeat. The archived replay of volunteer 428,220,421 in volunteer-replays.csv.gz, decompressed line 592, matches the drawing with a different order. [Comparison source](https://github.com/lcww1/turmite-highway-atlas/blob/v1.27.0/data/shape-review/volunteer-replays.csv.gz) [Evidence and scope](../../SOURCES.md#the-154-fifteen-letter-drawings)

The propagation check holds at move 89,436 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LRLRRRRRLLLRRRR.csv) · [Onset window and numbered turns](../../data/fifteen/evidence.zip) · [Verification](../../METHODS.md#the-154-fifteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LRLRRRRRLLLRRRR/highway`, `LRLRRRRRLLLRRRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLRRRRRLLLRRRR` in the evidence tables.

`python3 tools/evidence.py LRLRRRRRLLLRRRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLRRRRRLLLRRRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLRRRRRLLLRRRR 348 -2 -2 77554
```
<!-- /claim-evidence -->
