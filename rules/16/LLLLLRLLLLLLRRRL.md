# LLLLLRLLLLLLRRRL

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLLLRLLLLLLRRRL) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/c8c0c33c91d017a790f7.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLLLLRLLLLLLRRRL](../../images/LLLLLRLLLLLLRRRL.png)

| Quantity | Value |
|---|---:|
| First repeating position | 8,301,863 |
| Position and incoming heading | 8,301,864 |
| Full read/write event | 8,301,865 |
| Least period | 568 |
| Displacement (east, north) | (+2, +2) |

**Previously reported.** Volunteer 36,831 is the whole-word mirror. All three dated maps assign it to highway 1844. The atlas archived the physical trace in v1.30.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=36831&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L36832) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.30.0/data/sixteen/certificates.csv#L1988)

**Drawing and traversal.** 85 edges per shortest spatial repeat. The v1.30.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-224-sixteen-letter-drawings)

The propagation check holds at move 8,725,048 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLLLLRLLLLLLRRRL.csv) · [Onset window and numbered turns](../../data/sixteen/evidence.zip) · [Verification](../../METHODS.md#the-224-sixteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLLLLRLLLLLLRRRL/highway`, `LLLLLRLLLLLLRRRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLLLRLLLLLLRRRL` in the evidence tables.

`python3 tools/evidence.py LLLLLRLLLLLLRRRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLLLRLLLLLLRRRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLLLRLLLLLLRRRL 568 2 2 8301865
```
<!-- /claim-evidence -->
