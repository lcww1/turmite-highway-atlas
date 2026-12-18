# LLLRLLRLRLRRRL

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLRLLRLRLRRRL) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/9efb51435b687f0f52b0.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLLRLLRLRLRRRL](../../images/LLLRLLRLRLRRRL.png)

| Quantity | Value |
|---|---:|
| First repeating position | 45,736 |
| Position and incoming heading | 45,737 |
| Full read/write event | 45,741 |
| Least period | 972 |
| Displacement (east, north) | (-10, +2) |

**Previously reported.** Volunteer 8,887 is the whole-word mirror. All three dated maps assign it to highway 594. The atlas archived the physical trace in v1.24.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=8887&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L8888) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.24.0/data/fourteen/certificates.csv#L579)

**Drawing and traversal.** 202 edges per shortest spatial repeat. The v1.24.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-111-fourteen-letter-drawings)

The propagation check holds at move 63,180 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLLRLLRLRLRRRL.csv) · [Onset window and numbered turns](../../data/fourteen/evidence.zip) · [Verification](../../METHODS.md#the-111-fourteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLLRLLRLRLRRRL/highway`, `LLLRLLRLRLRRRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLRLLRLRLRRRL` in the evidence tables.

`python3 tools/evidence.py LLLRLLRLRLRRRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLRLLRLRLRRRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLRLLRLRLRRRL 972 -10 2 45741
```
<!-- /claim-evidence -->
