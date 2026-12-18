# LLRLRLRLLRRLLRRR

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRLRLRLLRRLLRRR) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/c374fc02d002684c55c1.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLRLRLRLLRRLLRRR](../../images/LLRLRLRLLRRLLRRR.png)

| Quantity | Value |
|---|---:|
| First repeating position | 43,766,330 |
| Position and incoming heading | 43,766,331 |
| Full read/write event | 43,766,331 |
| Least period | 236 |
| Displacement (east, north) | (+2, -2) |

**Previously reported.** Volunteer 58,964 is the literal spelling. All three dated maps assign it to highway 168. The atlas archived the physical trace in v1.30.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=58964&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L58965) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.30.0/data/sixteen/certificates.csv#L1476)

**Drawing and traversal.** 46 edges per shortest spatial repeat. The archived replay of volunteer 329,007,252 in volunteer-replays.csv.gz, decompressed line 460, matches the drawing with a different order. [Comparison source](https://github.com/lcww1/turmite-highway-atlas/blob/v1.27.0/data/shape-review/volunteer-replays.csv.gz) [Evidence and scope](../../SOURCES.md#the-224-sixteen-letter-drawings)

The propagation check holds at move 43,983,084 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLRLRLRLLRRLLRRR.csv) · [Onset window and numbered turns](../../data/sixteen/evidence.zip) · [Verification](../../METHODS.md#the-224-sixteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLRLRLRLLRRLLRRR/highway`, `LLRLRLRLLRRLLRRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRLRLRLLRRLLRRR` in the evidence tables.

`python3 tools/evidence.py LLRLRLRLLRRLLRRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRLRLRLLRRLLRRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRLRLRLLRRLLRRR 236 2 -2 43766331
```
<!-- /claim-evidence -->
