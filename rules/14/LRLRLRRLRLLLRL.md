# LRLRLRRLRLLLRL

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLRLRRLRLLLRL) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/e558395f15d6dbb51167.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LRLRLRRLRLLLRL](../../images/LRLRLRRLRLLLRL.png)

| Quantity | Value |
|---|---:|
| First repeating position | 42,333,022 |
| Position and incoming heading | 42,333,023 |
| Full read/write event | 42,333,023 |
| Least period | 1,206 |
| Displacement (east, north) | (+3, +9) |

**Previously reported.** Volunteer 11,925 is the whole-word mirror. All three dated maps assign it to highway 768. The atlas archived the physical trace in v1.24.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=11925&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L11926) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.24.0/data/fourteen/certificates.csv#L591)

**Drawing and traversal.** 299 edges per shortest spatial repeat. The v1.24.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-111-fourteen-letter-drawings)

The propagation check holds at move 42,572,470 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LRLRLRRLRLLLRL.csv) · [Onset window and numbered turns](../../data/fourteen/evidence.zip) · [Verification](../../METHODS.md#the-111-fourteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LRLRLRRLRLLLRL/highway`, `LRLRLRRLRLLLRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLRLRRLRLLLRL` in the evidence tables.

`python3 tools/evidence.py LRLRLRRLRLLLRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLRLRRLRLLLRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLRLRRLRLLLRL 1206 3 9 42333023
```
<!-- /claim-evidence -->
