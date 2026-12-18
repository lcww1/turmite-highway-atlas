# LLRLRLLLRLLRRLRL

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRLRLLLRLLRRLRL) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/e4e7caa45eb92f270643.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLRLRLLLRLLRRLRL](../../images/LLRLRLLLRLLRRLRL.png)

| Quantity | Value |
|---|---:|
| First repeating position | 33,773,176 |
| Position and incoming heading | 33,773,177 |
| Full read/write event | 33,773,178 |
| Least period | 248 |
| Displacement (east, north) | (+2, +2) |

**Previously reported.** Volunteer 42,731 is the whole-word mirror. All three dated maps assign it to highway 2054. The atlas archived the physical trace in v1.30.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=42731&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L42732) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.30.0/data/sixteen/certificates.csv#L1538)

**Drawing and traversal.** 44 edges per shortest spatial repeat. The v1.30.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-224-sixteen-letter-drawings)

The propagation check holds at move 33,775,864 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLRLRLLLRLLRRLRL.csv) · [Onset window and numbered turns](../../data/sixteen/evidence.zip) · [Verification](../../METHODS.md#the-224-sixteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLRLRLLLRLLRRLRL/highway`, `LLRLRLLLRLLRRLRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRLRLLLRLLRRLRL` in the evidence tables.

`python3 tools/evidence.py LLRLRLLLRLLRRLRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRLRLLLRLLRRLRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRLRLLLRLLRRLRL 248 2 2 33773178
```
<!-- /claim-evidence -->
