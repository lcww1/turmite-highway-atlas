# LLRLRRLLLLLLLRRL

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRLRRLLLLLLLRRL) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/3b82fc1d374e728baf1e.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLRLRRLLLLLLLRRL](../../images/LLRLRRLLLLLLLRRL.png)

| Quantity | Value |
|---|---:|
| First repeating position | 255,864 |
| Position and incoming heading | 255,865 |
| Full read/write event | 256,343 |
| Least period | 808 |
| Displacement (east, north) | (+2, +2) |

**Previously reported.** Volunteer 40,907 is the whole-word mirror. All three dated maps assign it to highway 1993. The atlas archived the physical trace in v1.30.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=40907&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L40908) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.30.0/data/sixteen/certificates.csv#L2055)

**Drawing and traversal.** 212 edges per shortest spatial repeat. The v1.30.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-224-sixteen-letter-drawings)

The propagation check holds at move 414,504 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLRLRRLLLLLLLRRL.csv) · [Onset window and numbered turns](../../data/sixteen/evidence.zip) · [Verification](../../METHODS.md#the-224-sixteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLRLRRLLLLLLLRRL/highway`, `LLRLRRLLLLLLLRRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRLRRLLLLLLLRRL` in the evidence tables.

`python3 tools/evidence.py LLRLRRLLLLLLLRRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRLRRLLLLLLLRRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRLRRLLLLLLLRRL 808 2 2 256343
```
<!-- /claim-evidence -->
