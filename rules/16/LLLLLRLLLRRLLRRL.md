# LLLLLRLLLRRLLRRL

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLLLRLLLRRLLRRL) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/d43d80ebd9e4476e9861.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLLLLRLLLRRLLRRL](../../images/LLLLLRLLLRRLLRRL.png)

| Quantity | Value |
|---|---:|
| First repeating position | 2,056 |
| Position and incoming heading | 2,057 |
| Full read/write event | 2,075 |
| Least period | 324 |
| Displacement (east, north) | (+2, +2) |

**Previously reported.** Volunteer 39,391 is the whole-word mirror. All three dated maps assign it to highway 1938. The atlas archived the physical trace in v1.30.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=39391&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L39392) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.30.0/data/sixteen/certificates.csv#L1758)

**Drawing and traversal.** 49 edges per shortest spatial repeat. The v1.30.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-224-sixteen-letter-drawings)

The propagation check holds at move 2,916 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLLLLRLLLRRLLRRL.csv) · [Onset window and numbered turns](../../data/sixteen/evidence.zip) · [Verification](../../METHODS.md#the-224-sixteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLLLLRLLLRRLLRRL/highway`, `LLLLLRLLLRRLLRRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLLLRLLLRRLLRRL` in the evidence tables.

`python3 tools/evidence.py LLLLLRLLLRRLLRRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLLLRLLLRRLLRRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLLLRLLLRRLLRRL 324 2 2 2075
```
<!-- /claim-evidence -->
