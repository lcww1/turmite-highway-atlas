# LRLRLRLRRLLRRLRL

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLRLRLRRLLRRLRL) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/501acf5020cec6b475be.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LRLRLRLRRLLRRLRL](../../images/LRLRLRLRRLLRRLRL.png)

| Quantity | Value |
|---|---:|
| First repeating position | 45,590,233 |
| Position and incoming heading | 45,590,234 |
| Full read/write event | 45,590,235 |
| Least period | 1,038 |
| Displacement (east, north) | (-5, -7) |

**Previously reported.** Volunteer 42,581 is the whole-word mirror. All three dated maps assign it to highway 2045. The atlas archived the physical trace in v1.30.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=42581&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L42582) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.30.0/data/sixteen/certificates.csv#L2087)

**Drawing and traversal.** 316 edges per shortest spatial repeat. The v1.30.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-224-sixteen-letter-drawings)

The propagation check holds at move 45,782,155 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LRLRLRLRRLLRRLRL.csv) · [Onset window and numbered turns](../../data/sixteen/evidence.zip) · [Verification](../../METHODS.md#the-224-sixteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LRLRLRLRRLLRRLRL/highway`, `LRLRLRLRRLLRRLRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLRLRLRRLLRRLRL` in the evidence tables.

`python3 tools/evidence.py LRLRLRLRRLLRRLRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLRLRLRRLLRRLRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLRLRLRRLLRRLRL 1038 -5 -7 45590235
```
<!-- /claim-evidence -->
