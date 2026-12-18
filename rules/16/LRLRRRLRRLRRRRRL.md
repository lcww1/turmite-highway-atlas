# LRLRRRLRRLRRRRRL

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLRRRLRRLRRRRRL) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/38793ea0e396e38782ba.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LRLRRRLRRLRRRRRL](../../images/LRLRRRLRRLRRRRRL.png)

| Quantity | Value |
|---|---:|
| First repeating position | 15,880 |
| Position and incoming heading | 15,881 |
| Full read/write event | 16,038 |
| Least period | 172 |
| Displacement (east, north) | (+2, +2) |

**Previously reported.** Volunteer 33,349 is the whole-word mirror. All three dated maps assign it to highway 127. The atlas archived the physical trace in v1.30.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=33349&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L33350) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.30.0/data/sixteen/certificates.csv#L1020)

**Drawing and traversal.** 45 edges per shortest spatial repeat. The archived replay of volunteer 125,672,442 in volunteer-replays.csv.gz, decompressed line 172, matches the drawing with a different order. [Comparison source](https://github.com/lcww1/turmite-highway-atlas/blob/v1.27.0/data/shape-review/volunteer-replays.csv.gz) [Evidence and scope](../../SOURCES.md#the-224-sixteen-letter-drawings)

The propagation check holds at move 22,188 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LRLRRRLRRLRRRRRL.csv) · [Onset window and numbered turns](../../data/sixteen/evidence.zip) · [Verification](../../METHODS.md#the-224-sixteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LRLRRRLRRLRRRRRL/highway`, `LRLRRRLRRLRRRRRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLRRRLRRLRRRRRL` in the evidence tables.

`python3 tools/evidence.py LRLRRRLRRLRRRRRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLRRRLRRLRRRRRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLRRRLRRLRRRRRL 172 2 2 16038
```
<!-- /claim-evidence -->
