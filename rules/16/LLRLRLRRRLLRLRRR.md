# LLRLRLRRRLLRLRRR

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRLRLRRRLLRLRRR) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/84c71072c986c7a1e3c7.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLRLRLRRRLLRLRRR](../../images/LLRLRLRRRLLRLRRR.png)

| Quantity | Value |
|---|---:|
| First repeating position | 13,390,785 |
| Position and incoming heading | 13,390,786 |
| Full read/write event | 13,390,786 |
| Least period | 1,418 |
| Displacement (east, north) | (+3, -9) |

**Previously reported.** Volunteer 59,860 is the literal spelling. All three dated maps assign it to highway 2579. The atlas archived the physical trace in v1.30.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=59860&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L59861) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.30.0/data/sixteen/certificates.csv#L2143)

**Drawing and traversal.** 345 edges per shortest spatial repeat. The v1.30.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-224-sixteen-letter-drawings)

The propagation check holds at move 13,594,019 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLRLRLRRRLLRLRRR.csv) · [Onset window and numbered turns](../../data/sixteen/evidence.zip) · [Verification](../../METHODS.md#the-224-sixteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLRLRLRRRLLRLRRR/highway`, `LLRLRLRRRLLRLRRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRLRLRRRLLRLRRR` in the evidence tables.

`python3 tools/evidence.py LLRLRLRRRLLRLRRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRLRLRRRLLRLRRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRLRLRRRLLRLRRR 1418 3 -9 13390786
```
<!-- /claim-evidence -->
