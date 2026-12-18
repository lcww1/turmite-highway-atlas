# LRLRRLLLRLLRRRRL

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLRRLLLRLLRRRRL) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/7a969393dca649696798.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LRLRRLLLRLLRRRRL](../../images/LRLRRLLLRLLRRRRL.png)

| Quantity | Value |
|---|---:|
| First repeating position | 48,288,087 |
| Position and incoming heading | 48,288,088 |
| Full read/write event | 48,288,088 |
| Least period | 312 |
| Displacement (east, north) | (-2, -2) |

**Previously reported.** Volunteer 34,533 is the whole-word mirror. All three dated maps assign it to highway 1769. The atlas archived the physical trace in v1.30.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=34533&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L34534) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.30.0/data/sixteen/certificates.csv#L1732)

**Drawing and traversal.** 77 edges per shortest spatial repeat. The v1.30.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-224-sixteen-letter-drawings)

The propagation check holds at move 48,562,488 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LRLRRLLLRLLRRRRL.csv) · [Onset window and numbered turns](../../data/sixteen/evidence.zip) · [Verification](../../METHODS.md#the-224-sixteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LRLRRLLLRLLRRRRL/highway`, `LRLRRLLLRLLRRRRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLRRLLLRLLRRRRL` in the evidence tables.

`python3 tools/evidence.py LRLRRLLLRLLRRRRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLRRLLLRLLRRRRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLRRLLLRLLRRRRL 312 -2 -2 48288088
```
<!-- /claim-evidence -->
