# LLRRRLLRLRLLLRR

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRRRLLRLRLLLRR) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/8db9d260ee29eb9f2202.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLRRRLLRLRLLLRR](../../images/LLRRRLLRLRLLLRR.png)

| Quantity | Value |
|---|---:|
| First repeating position | 9,619,992 |
| Position and incoming heading | 9,619,993 |
| Full read/write event | 9,620,165 |
| Least period | 172 |
| Displacement (east, north) | (+2, +2) |

**Previously reported.** Volunteer 25,244 is the literal spelling. All three dated maps assign it to highway 1366. The atlas archived the physical trace in v1.27.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=25244&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L25245) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.27.0/data/fifteen/certificates.csv#L534)

**Drawing and traversal.** 33 edges per shortest spatial repeat. The archived replay of volunteer 253,340,863 in volunteer-replays.csv.gz, decompressed line 353, matches the drawing with a different order. [Comparison source](https://github.com/lcww1/turmite-highway-atlas/blob/v1.27.0/data/shape-review/volunteer-replays.csv.gz) [Evidence and scope](../../SOURCES.md#the-154-fifteen-letter-drawings)

The propagation check holds at move 9,687,212 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLRRRLLRLRLLLRR.csv) · [Onset window and numbered turns](../../data/fifteen/evidence.zip) · [Verification](../../METHODS.md#the-154-fifteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLRRRLLRLRLLLRR/highway`, `LLRRRLLRLRLLLRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRRRLLRLRLLLRR` in the evidence tables.

`python3 tools/evidence.py LLRRRLLRLRLLLRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRRRLLRLRLLLRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRRRLLRLRLLLRR 172 2 2 9620165
```
<!-- /claim-evidence -->
