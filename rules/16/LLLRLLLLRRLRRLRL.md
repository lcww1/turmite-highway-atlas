# LLLRLLLLRRLRRLRL

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLRLLLLRRLRRLRL) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/411457b96d11ef23b2f5.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLLRLLLLRRLRRLRL](../../images/LLLRLLLLRRLRRLRL.png)

| Quantity | Value |
|---|---:|
| First repeating position | 44,102,110 |
| Position and incoming heading | 44,102,111 |
| Full read/write event | 44,102,118 |
| Least period | 1,680 |
| Displacement (east, north) | (-6, -6) |

**Previously reported.** Volunteer 42,231 is the whole-word mirror. All three dated maps assign it to highway 2037. The atlas archived the physical trace in v1.30.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=42231&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L42232) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.30.0/data/sixteen/certificates.csv#L2152)

**Drawing and traversal.** 297 edges per shortest spatial repeat. The v1.30.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-224-sixteen-letter-drawings)

The propagation check holds at move 44,443,280 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLLRLLLLRRLRRLRL.csv) · [Onset window and numbered turns](../../data/sixteen/evidence.zip) · [Verification](../../METHODS.md#the-224-sixteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLLRLLLLRRLRRLRL/highway`, `LLLRLLLLRRLRRLRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLRLLLLRRLRRLRL` in the evidence tables.

`python3 tools/evidence.py LLLRLLLLRRLRRLRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLRLLLLRRLRRLRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLRLLLLRRLRRLRL 1680 -6 -6 44102118
```
<!-- /claim-evidence -->
