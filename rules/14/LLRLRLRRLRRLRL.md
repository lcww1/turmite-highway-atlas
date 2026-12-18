# LLRLRLRRLRRLRL

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRLRLRRLRRLRL) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/2d7945247bc540c67145.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLRLRLRRLRRLRL](../../images/LLRLRLRRLRRLRL.png)

| Quantity | Value |
|---|---:|
| First repeating position | 86,278,231 |
| Position and incoming heading | 86,278,232 |
| Full read/write event | 86,278,234 |
| Least period | 176 |
| Displacement (east, north) | (+2, -2) |

**Previously reported.** Volunteer 10,539 is the whole-word mirror. All three dated maps assign it to highway 284. The atlas archived the physical trace in v1.24.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=10539&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L10540) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.24.0/data/fourteen/certificates.csv#L290)

**Drawing and traversal.** 50 edges per shortest spatial repeat. The archived replay of volunteer 25,237,012 in volunteer-replays.csv.gz, decompressed line 33, matches the drawing with a different order. [Comparison source](https://github.com/lcww1/turmite-highway-atlas/blob/v1.24.0/data/shape-review/volunteer-replays.csv.gz) [Evidence and scope](../../SOURCES.md#the-111-fourteen-letter-drawings)

The propagation check holds at move 86,327,472 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLRLRLRRLRRLRL.csv) · [Onset window and numbered turns](../../data/fourteen/evidence.zip) · [Verification](../../METHODS.md#the-111-fourteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLRLRLRRLRRLRL/highway`, `LLRLRLRRLRRLRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRLRLRRLRRLRL` in the evidence tables.

`python3 tools/evidence.py LLRLRLRRLRRLRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRLRLRRLRRLRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRLRLRRLRRLRL 176 2 -2 86278234
```
<!-- /claim-evidence -->
