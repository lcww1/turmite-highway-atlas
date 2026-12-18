# LLLLLRRRLLLRR

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLLLRRRLLLRR) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/56802f680bc938a380f7.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLLLLRRRLLLRR](../../images/LLLLLRRRLLLRR.png)

| Quantity | Value |
|---|---:|
| First repeating position | 4,398 |
| Position and incoming heading | 4,399 |
| Full read/write event | 4,401 |
| Least period | 200 |
| Displacement (east, north) | (+2, +2) |

**Previously reported.** Volunteer 6,368 is the literal spelling. All three dated maps assign it to highway 454. The atlas archived the physical trace in v1.21.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=6368&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L6369) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.21.0/data/thirteen/certificates.csv#L188)

**Drawing and traversal.** 32 edges per shortest spatial repeat. The archived replay of volunteer 46,386,751 in volunteer-replays.csv.gz, decompressed line 62, matches the drawing with a different order. [Comparison source](https://github.com/lcww1/turmite-highway-atlas/blob/v1.21.0/data/shape-review/volunteer-replays.csv.gz) [Evidence and scope](../../SOURCES.md#the-72-thirteen-letter-drawings)

The propagation check holds at move 6,600 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLLLLRRRLLLRR.csv) · [Onset window and numbered turns](../../data/thirteen/evidence.zip) · [Verification](../../METHODS.md#the-72-thirteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLLLLRRRLLLRR/highway`, `LLLLLRRRLLLRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLLLRRRLLLRR` in the evidence tables.

`python3 tools/evidence.py LLLLLRRRLLLRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLLLRRRLLLRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLLLRRRLLLRR 200 2 2 4401
```
<!-- /claim-evidence -->
