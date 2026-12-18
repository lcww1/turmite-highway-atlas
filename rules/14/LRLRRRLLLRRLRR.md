# LRLRRRLLLRRLRR

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLRRRLLLRRLRR) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/12b1997f0c8481d7d779.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LRLRRRLLLRRLRR](../../images/LRLRRRLLLRRLRR.png)

| Quantity | Value |
|---|---:|
| First repeating position | 1,428 |
| Position and incoming heading | 1,429 |
| Full read/write event | 1,466 |
| Least period | 186 |
| Displacement (east, north) | (+1, +3) |

**Previously reported.** Volunteer 13,882 is the literal spelling. All three dated maps assign it to highway 859. The atlas archived the physical trace in v1.24.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=13882&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L13883) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.24.0/data/fourteen/certificates.csv#L313)

**Drawing and traversal.** 52 edges per shortest spatial repeat. The v1.24.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-111-fourteen-letter-drawings)

The propagation check holds at move 1,674 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LRLRRRLLLRRLRR.csv) · [Onset window and numbered turns](../../data/fourteen/evidence.zip) · [Verification](../../METHODS.md#the-111-fourteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LRLRRRLLLRRLRR/highway`, `LRLRRRLLLRRLRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLRRRLLLRRLRR` in the evidence tables.

`python3 tools/evidence.py LRLRRRLLLRRLRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLRRRLLLRRLRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLRRRLLLRRLRR 186 1 3 1466
```
<!-- /claim-evidence -->
