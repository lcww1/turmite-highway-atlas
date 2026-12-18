# LRLRRRLRRRLRLRL

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLRRRLRRRLRLRL) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/fbacd41e05e4c4a8f304.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LRLRRRLRRRLRLRL](../../images/LRLRRRLRRRLRLRL.png)

| Quantity | Value |
|---|---:|
| First repeating position | 10,390,252 |
| Position and incoming heading | 10,390,253 |
| Full read/write event | 10,390,257 |
| Least period | 1,092 |
| Displacement (east, north) | (-6, +6) |

**Previously reported.** Volunteer 21,573 is the whole-word mirror. All three dated maps assign it to highway 1215. The atlas archived the physical trace in v1.27.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=21573&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L21574) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.27.0/data/fifteen/certificates.csv#L1111)

**Drawing and traversal.** 237 edges per shortest spatial repeat. The v1.27.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-154-fifteen-letter-drawings)

The propagation check holds at move 10,624,068 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LRLRRRLRRRLRLRL.csv) · [Onset window and numbered turns](../../data/fifteen/evidence.zip) · [Verification](../../METHODS.md#the-154-fifteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LRLRRRLRRRLRLRL/highway`, `LRLRRRLRRRLRLRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLRRRLRRRLRLRL` in the evidence tables.

`python3 tools/evidence.py LRLRRRLRRRLRLRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLRRRLRRRLRLRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLRRRLRRRLRLRL 1092 -6 6 10390257
```
<!-- /claim-evidence -->
