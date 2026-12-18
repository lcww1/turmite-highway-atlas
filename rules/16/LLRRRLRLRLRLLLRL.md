# LLRRRLRLRLRLLLRL

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRRRLRLRLRLLLRL) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/ea6b6311bb3bf4649eb9.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLRRRLRLRLRLLLRL](../../images/LLRRRLRLRLRLLLRL.png)

| Quantity | Value |
|---|---:|
| First repeating position | 1,951 |
| Position and incoming heading | 1,952 |
| Full read/write event | 1,956 |
| Least period | 688 |
| Displacement (east, north) | (-6, +6) |

**Previously reported.** Volunteer 47,779 is the whole-word mirror. All three dated maps assign it to highway 2207. The atlas archived the physical trace in v1.30.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=47779&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L47780) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.30.0/data/sixteen/certificates.csv#L2023)

**Drawing and traversal.** 152 edges per shortest spatial repeat. The v1.30.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-224-sixteen-letter-drawings)

The propagation check holds at move 3,440 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLRRRLRLRLRLLLRL.csv) · [Onset window and numbered turns](../../data/sixteen/evidence.zip) · [Verification](../../METHODS.md#the-224-sixteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLRRRLRLRLRLLLRL/highway`, `LLRRRLRLRLRLLLRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRRRLRLRLRLLLRL` in the evidence tables.

`python3 tools/evidence.py LLRRRLRLRLRLLLRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRRRLRLRLRLLLRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRRRLRLRLRLLLRL 688 -6 6 1956
```
<!-- /claim-evidence -->
