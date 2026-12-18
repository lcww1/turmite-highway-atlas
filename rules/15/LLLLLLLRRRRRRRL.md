# LLLLLLLRRRRRRRL

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLLLLLRRRRRRRL) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/3eb07ca0ac1db0744409.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLLLLLLRRRRRRRL](../../images/LLLLLLLRRRRRRRL.png)

| Quantity | Value |
|---|---:|
| First repeating position | 529,259 |
| Position and incoming heading | 529,260 |
| Full read/write event | 529,261 |
| Least period | 12,144 |
| Displacement (east, north) | (-30, -30) |

**Previously reported.** Volunteer 16,511 is the whole-word mirror. All three dated maps assign it to highway 989. The atlas archived the physical trace in v1.27.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=16511&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L16512) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.27.0/data/fifteen/certificates.csv#L1170)

**Drawing and traversal.** 340 edges per shortest spatial repeat. The v1.27.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-154-fifteen-letter-drawings)

The propagation check holds at move 789,360 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLLLLLLRRRRRRRL.csv) · [Onset window and numbered turns](../../data/fifteen/evidence.zip) · [Verification](../../METHODS.md#the-154-fifteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLLLLLLRRRRRRRL/highway`, `LLLLLLLRRRRRRRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLLLLLRRRRRRRL` in the evidence tables.

`python3 tools/evidence.py LLLLLLLRRRRRRRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLLLLLRRRRRRRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLLLLLRRRRRRRL 12144 -30 -30 529261
```
<!-- /claim-evidence -->
