# LLRLRLLLRLLLLLL

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRLRLLLRLLLLLL) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/3e4884471daf0155ba07.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLRLRLLLRLLLLLL](../../images/LLRLRLLLRLLLLLL.png)

| Quantity | Value |
|---|---:|
| First repeating position | 144,909 |
| Position and incoming heading | 144,910 |
| Full read/write event | 145,322 |
| Least period | 428 |
| Displacement (east, north) | (-2, +2) |

**Previously reported.** Volunteer 32,491 is the whole-word mirror. All three dated maps assign it to highway 1677. The atlas archived the physical trace in v1.27.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=32491&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L32492) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.27.0/data/fifteen/certificates.csv#L1007)

**Drawing and traversal.** 106 edges per shortest spatial repeat. The archived replay of volunteer 5,604,040 in volunteer-replays.csv.gz, decompressed line 733, matches the drawing with a different order. [Comparison source](https://github.com/lcww1/turmite-highway-atlas/blob/v1.27.0/data/shape-review/volunteer-replays.csv.gz) [Evidence and scope](../../SOURCES.md#the-154-fifteen-letter-drawings)

The propagation check holds at move 219,564 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLRLRLLLRLLLLLL.csv) · [Onset window and numbered turns](../../data/fifteen/evidence.zip) · [Verification](../../METHODS.md#the-154-fifteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLRLRLLLRLLLLLL/highway`, `LLRLRLLLRLLLLLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRLRLLLRLLLLLL` in the evidence tables.

`python3 tools/evidence.py LLRLRLLLRLLLLLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRLRLLLRLLLLLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRLRLLLRLLLLLL 428 -2 2 145322
```
<!-- /claim-evidence -->
