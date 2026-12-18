# LLLRLRRLLRRLRRL

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLRLRRLLRRLRRL) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/7bac87a7796b43d1fb9b.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLLRLRRLLRRLRRL](../../images/LLLRLRRLLRRLRRL.png)

| Quantity | Value |
|---|---:|
| First repeating position | 1,978,870 |
| Position and incoming heading | 1,978,871 |
| Full read/write event | 1,978,872 |
| Least period | 216 |
| Displacement (east, north) | (+2, -2) |

**Previously reported.** Volunteer 18,839 is the whole-word mirror. All three dated maps assign it to highway 1094. The atlas archived the physical trace in v1.27.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=18839&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L18840) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.27.0/data/fifteen/certificates.csv#L722)

**Drawing and traversal.** 47 edges per shortest spatial repeat. The archived replay of volunteer 471,687,824 in volunteer-replays.csv.gz, decompressed line 650, matches the drawing with a different order. [Comparison source](https://github.com/lcww1/turmite-highway-atlas/blob/v1.27.0/data/shape-review/volunteer-replays.csv.gz) [Evidence and scope](../../SOURCES.md#the-154-fifteen-letter-drawings)

The propagation check holds at move 1,990,872 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLLRLRRLLRRLRRL.csv) · [Onset window and numbered turns](../../data/fifteen/evidence.zip) · [Verification](../../METHODS.md#the-154-fifteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLLRLRRLLRRLRRL/highway`, `LLLRLRRLLRRLRRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLRLRRLLRRLRRL` in the evidence tables.

`python3 tools/evidence.py LLLRLRRLLRRLRRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLRLRRLLRRLRRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLRLRRLLRRLRRL 216 2 -2 1978872
```
<!-- /claim-evidence -->
