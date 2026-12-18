# LLLLLRRLLLLRLRRL

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLLLRRLLLLRLRRL) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/6f4ef14448f52a922009.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLLLLRRLLLLRLRRL](../../images/LLLLLRRLLLLRLRRL.png)

| Quantity | Value |
|---|---:|
| First repeating position | 5,817 |
| Position and incoming heading | 5,818 |
| Full read/write event | 5,818 |
| Least period | 1,356 |
| Displacement (east, north) | (+6, +6) |

**Previously reported.** Volunteer 38,815 is the whole-word mirror. All three dated maps assign it to highway 1918. The atlas archived the physical trace in v1.30.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=38815&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L38816) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.30.0/data/sixteen/certificates.csv#L2137)

**Drawing and traversal.** 136 edges per shortest spatial repeat. The v1.30.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-224-sixteen-letter-drawings)

The propagation check holds at move 12,204 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLLLLRRLLLLRLRRL.csv) · [Onset window and numbered turns](../../data/sixteen/evidence.zip) · [Verification](../../METHODS.md#the-224-sixteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLLLLRRLLLLRLRRL/highway`, `LLLLLRRLLLLRLRRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLLLRRLLLLRLRRL` in the evidence tables.

`python3 tools/evidence.py LLLLLRRLLLLRLRRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLLLRRLLLLRLRRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLLLRRLLLLRLRRL 1356 6 6 5818
```
<!-- /claim-evidence -->
