# LLRLRLRRLLLRRR

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRLRLRRLLLRRR) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/81e5c7b66cd950182c39.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLRLRLRRLLLRRR](../../images/LLRLRLRRLLLRRR.png)

| Quantity | Value |
|---|---:|
| First repeating position | 11,516,922 |
| Position and incoming heading | 11,516,923 |
| Full read/write event | 11,516,925 |
| Least period | 260 |
| Displacement (east, north) | (+2, +2) |

**Previously reported.** Volunteer 14,548 is the literal spelling. All three dated maps assign it to highway 896. The atlas archived the physical trace in v1.24.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=14548&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L14549) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.24.0/data/fourteen/certificates.csv#L443)

**Drawing and traversal.** 78 edges per shortest spatial repeat. The v1.24.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-111-fourteen-letter-drawings)

The propagation check holds at move 11,714,820 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLRLRLRRLLLRRR.csv) · [Onset window and numbered turns](../../data/fourteen/evidence.zip) · [Verification](../../METHODS.md#the-111-fourteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLRLRLRRLLLRRR/highway`, `LLRLRLRRLLLRRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRLRLRRLLLRRR` in the evidence tables.

`python3 tools/evidence.py LLRLRLRRLLLRRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRLRLRRLLLRRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRLRLRRLLLRRR 260 2 2 11516925
```
<!-- /claim-evidence -->
