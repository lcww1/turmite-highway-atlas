# LLLLLRLLRLRLRLRL

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLLLRLLRLRLRLRL) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/ed246983e245ed109ced.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLLLLRLLRLRLRLRL](../../images/LLLLLRLLRLRLRLRL.png)

| Quantity | Value |
|---|---:|
| First repeating position | 46,889,894 |
| Position and incoming heading | 46,889,895 |
| Full read/write event | 46,889,898 |
| Least period | 2,236 |
| Displacement (east, north) | (-10, +10) |

**Previously reported.** Volunteer 43,743 is the whole-word mirror. All three dated maps assign it to highway 2081. The atlas archived the physical trace in v1.30.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=43743&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L43744) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.30.0/data/sixteen/certificates.csv#L2167)

**Drawing and traversal.** 255 edges per shortest spatial repeat. The v1.30.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-224-sixteen-letter-drawings)

The propagation check holds at move 47,283,716 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLLLLRLLRLRLRLRL.csv) · [Onset window and numbered turns](../../data/sixteen/evidence.zip) · [Verification](../../METHODS.md#the-224-sixteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLLLLRLLRLRLRLRL/highway`, `LLLLLRLLRLRLRLRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLLLRLLRLRLRLRL` in the evidence tables.

`python3 tools/evidence.py LLLLLRLLRLRLRLRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLLLRLLRLRLRLRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLLLRLLRLRLRLRL 2236 -10 10 46889898
```
<!-- /claim-evidence -->
