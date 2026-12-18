# LLLLLLRLLLLRRLRL

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLLLLRLLLLRRLRL) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/c6c7fab73296632e5484.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLLLLLRLLLLRRLRL](../../images/LLLLLLRLLLLRRLRL.png)

| Quantity | Value |
|---|---:|
| First repeating position | 51,646,431 |
| Position and incoming heading | 51,646,432 |
| Full read/write event | 51,646,470 |
| Least period | 408 |
| Displacement (east, north) | (+2, -2) |

**Previously reported.** Volunteer 42,943 is the whole-word mirror. All three dated maps assign it to highway 2066. The atlas archived the physical trace in v1.30.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=42943&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L42944) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.30.0/data/sixteen/certificates.csv#L1878)

**Drawing and traversal.** 56 edges per shortest spatial repeat. The archived replay of volunteer 52,000 in spatial-replays.csv.gz, decompressed line 848, matches the drawing with a different order. [Comparison source](https://github.com/lcww1/turmite-highway-atlas/blob/v1.27.0/data/shape-review/spatial-replays.csv.gz) [Evidence and scope](../../SOURCES.md#the-224-sixteen-letter-drawings)

The propagation check holds at move 51,806,616 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLLLLLRLLLLRRLRL.csv) · [Onset window and numbered turns](../../data/sixteen/evidence.zip) · [Verification](../../METHODS.md#the-224-sixteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLLLLLRLLLLRRLRL/highway`, `LLLLLLRLLLLRRLRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLLLLRLLLLRRLRL` in the evidence tables.

`python3 tools/evidence.py LLLLLLRLLLLRRLRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLLLLRLLLLRRLRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLLLLRLLLLRRLRL 408 2 -2 51646470
```
<!-- /claim-evidence -->
