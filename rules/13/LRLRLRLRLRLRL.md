# LRLRLRLRLRLRL

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLRLRLRLRLRL) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/ab5671f020a9be988e7c.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LRLRLRLRLRLRL](../../images/LRLRLRLRLRLRL.png)

| Quantity | Value |
|---|---:|
| First repeating position | 4,394 |
| Position and incoming heading | 4,395 |
| Full read/write event | 4,395 |
| Least period | 894 |
| Displacement (east, north) | (+11, -7) |

**Previously reported.** Volunteer 5,461 is the whole-word mirror. All three dated maps assign it to highway 410. The atlas archived the physical trace in v1.21.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=5461&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L5462) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.21.0/data/thirteen/certificates.csv#L289)

**Drawing and traversal.** 316 edges per shortest spatial repeat. The v1.21.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-72-thirteen-letter-drawings)

The propagation check holds at move 8,046 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LRLRLRLRLRLRL.csv) · [Onset window and numbered turns](../../data/thirteen/evidence.zip) · [Verification](../../METHODS.md#the-72-thirteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LRLRLRLRLRLRL/highway`, `LRLRLRLRLRLRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLRLRLRLRLRL` in the evidence tables.

`python3 tools/evidence.py LRLRLRLRLRLRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLRLRLRLRLRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLRLRLRLRLRL 894 11 -7 4395
```
<!-- /claim-evidence -->
