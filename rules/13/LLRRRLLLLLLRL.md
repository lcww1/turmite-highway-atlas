# LLRRRLLLLLLRL

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRRRLLLLLLRL) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/fd60688cf58e0363daf9.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLRRRLLLLLLRL](../../images/LLRRRLLLLLLRL.png)

| Quantity | Value |
|---|---:|
| First repeating position | 12,295,931 |
| Position and incoming heading | 12,295,932 |
| Full read/write event | 12,295,932 |
| Least period | 360 |
| Displacement (east, north) | (+2, +2) |

**Previously reported.** Volunteer 6,115 is the whole-word mirror. All three dated maps assign it to highway 449. The atlas archived the physical trace in v1.21.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=6115&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L6116) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.21.0/data/thirteen/certificates.csv#L251)

**Drawing and traversal.** 54 edges per shortest spatial repeat. The archived replay of volunteer 293,103,681 in volunteer-replays.csv.gz, decompressed line 412, matches the drawing with a different order. [Comparison source](https://github.com/lcww1/turmite-highway-atlas/blob/v1.21.0/data/shape-review/volunteer-replays.csv.gz) [Evidence and scope](../../SOURCES.md#the-72-thirteen-letter-drawings)

The propagation check holds at move 12,534,120 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLRRRLLLLLLRL.csv) · [Onset window and numbered turns](../../data/thirteen/evidence.zip) · [Verification](../../METHODS.md#the-72-thirteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLRRRLLLLLLRL/highway`, `LLRRRLLLLLLRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRRRLLLLLLRL` in the evidence tables.

`python3 tools/evidence.py LLRRRLLLLLLRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRRRLLLLLLRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRRRLLLLLLRL 360 2 2 12295932
```
<!-- /claim-evidence -->
