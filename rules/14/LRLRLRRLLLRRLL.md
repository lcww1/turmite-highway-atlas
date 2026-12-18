# LRLRLRRLLLRRLL

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLRLRRLLLRRLL) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/ca6787d5d0184fd8d81e.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LRLRLRRLLLRRLL](../../images/LRLRLRRLLLRRLL.png)

| Quantity | Value |
|---|---:|
| First repeating position | 1,925 |
| Position and incoming heading | 1,926 |
| Full read/write event | 1,928 |
| Least period | 524 |
| Displacement (east, north) | (+0, +8) |

**Previously reported.** Volunteer 13,205 is the whole-word mirror. All three dated maps assign it to highway 826. The atlas archived the physical trace in v1.24.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=13205&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L13206) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.24.0/data/fourteen/certificates.csv#L545)

**Drawing and traversal.** 161 edges per shortest spatial repeat. The v1.24.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-111-fourteen-letter-drawings)

The propagation check holds at move 2,620 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LRLRLRRLLLRRLL.csv) · [Onset window and numbered turns](../../data/fourteen/evidence.zip) · [Verification](../../METHODS.md#the-111-fourteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LRLRLRRLLLRRLL/highway`, `LRLRLRRLLLRRLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLRLRRLLLRRLL` in the evidence tables.

`python3 tools/evidence.py LRLRLRRLLLRRLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLRLRRLLLRRLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLRLRRLLLRRLL 524 0 8 1928
```
<!-- /claim-evidence -->
