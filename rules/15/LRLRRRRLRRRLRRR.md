# LRLRRRRLRRRLRRR

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLRRRRLRRRLRRR) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/08ff0e16f960461c2746.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LRLRRRRLRRRLRRR](../../images/LRLRRRRLRRRLRRR.png)

| Quantity | Value |
|---|---:|
| First repeating position | 185,552 |
| Position and incoming heading | 185,553 |
| Full read/write event | 185,763 |
| Least period | 212 |
| Displacement (east, north) | (-2, +2) |

**Previously reported.** Volunteer 30,586 is the literal spelling. All three dated maps assign it to highway 1597. The atlas archived the physical trace in v1.27.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=30586&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L30587) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.27.0/data/fifteen/certificates.csv#L716)

**Drawing and traversal.** 53 edges per shortest spatial repeat. The archived replay of volunteer 54,517,498 in volunteer-replays.csv.gz, decompressed line 71, matches the drawing with a different order. [Comparison source](https://github.com/lcww1/turmite-highway-atlas/blob/v1.27.0/data/shape-review/volunteer-replays.csv.gz) [Evidence and scope](../../SOURCES.md#the-154-fifteen-letter-drawings)

The propagation check holds at move 217,300 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LRLRRRRLRRRLRRR.csv) · [Onset window and numbered turns](../../data/fifteen/evidence.zip) · [Verification](../../METHODS.md#the-154-fifteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LRLRRRRLRRRLRRR/highway`, `LRLRRRRLRRRLRRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLRRRRLRRRLRRR` in the evidence tables.

`python3 tools/evidence.py LRLRRRRLRRRLRRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLRRRRLRRRLRRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLRRRRLRRRLRRR 212 -2 2 185763
```
<!-- /claim-evidence -->
