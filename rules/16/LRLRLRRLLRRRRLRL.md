# LRLRLRRLLRRRRLRL

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLRLRRLLRRRRLRL) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/e149cfc6f24d7bc390d5.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LRLRLRRLLRRRRLRL](../../images/LRLRLRRLLRRRRLRL.png)

| Quantity | Value |
|---|---:|
| First repeating position | 1,718 |
| Position and incoming heading | 1,719 |
| Full read/write event | 1,720 |
| Least period | 1,482 |
| Displacement (east, north) | (-3, +13) |

**Previously reported.** Volunteer 41,365 is the whole-word mirror. All three dated maps assign it to highway 2004. The atlas archived the physical trace in v1.30.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=41365&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L41366) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.30.0/data/sixteen/certificates.csv#L2146)

**Drawing and traversal.** 451 edges per shortest spatial repeat. The v1.30.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-224-sixteen-letter-drawings)

The propagation check holds at move 4,446 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LRLRLRRLLRRRRLRL.csv) · [Onset window and numbered turns](../../data/sixteen/evidence.zip) · [Verification](../../METHODS.md#the-224-sixteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LRLRLRRLLRRRRLRL/highway`, `LRLRLRRLLRRRRLRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLRLRRLLRRRRLRL` in the evidence tables.

`python3 tools/evidence.py LRLRLRRLLRRRRLRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLRLRRLLRRRRLRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLRLRRLLRRRRLRL 1482 -3 13 1720
```
<!-- /claim-evidence -->
