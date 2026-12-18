# LRLRLRLLRRRLLL

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLRLRLLRRRLLL) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/d92f571f41a22cd0823e.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LRLRLRLLRRRLLL](../../images/LRLRLRLLRRRLLL.png)

| Quantity | Value |
|---|---:|
| First repeating position | 32,936,283 |
| Position and incoming heading | 32,936,284 |
| Full read/write event | 32,936,284 |
| Least period | 208 |
| Displacement (east, north) | (+2, +2) |

**Previously reported.** Volunteer 14,549 is the whole-word mirror. All three dated maps assign it to highway 902. The atlas archived the physical trace in v1.24.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=14549&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L14550) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.24.0/data/fourteen/certificates.csv#L368)

**Drawing and traversal.** 62 edges per shortest spatial repeat. The v1.24.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-111-fourteen-letter-drawings)

The propagation check holds at move 33,013,968 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LRLRLRLLRRRLLL.csv) · [Onset window and numbered turns](../../data/fourteen/evidence.zip) · [Verification](../../METHODS.md#the-111-fourteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LRLRLRLLRRRLLL/highway`, `LRLRLRLLRRRLLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLRLRLLRRRLLL` in the evidence tables.

`python3 tools/evidence.py LRLRLRLLRRRLLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLRLRLLRRRLLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLRLRLLRRRLLL 208 2 2 32936284
```
<!-- /claim-evidence -->
