# LRLRRRLRLLRLRLLL

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLRRRLRLLRLRLLL) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/d5c27b7d6da4892eabeb.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LRLRRRLRLLRLRLLL](../../images/LRLRRRLRLLRLRLLL.png)

| Quantity | Value |
|---|---:|
| First repeating position | 19,456,707 |
| Position and incoming heading | 19,456,708 |
| Full read/write event | 19,457,055 |
| Least period | 398 |
| Displacement (east, north) | (+1, +3) |

**Previously reported.** Volunteer 60,229 is the whole-word mirror. All three dated maps assign it to highway 2594. The atlas archived the physical trace in v1.30.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=60229&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L60230) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.30.0/data/sixteen/certificates.csv#L1868)

**Drawing and traversal.** 76 edges per shortest spatial repeat. The v1.30.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-224-sixteen-letter-drawings)

The propagation check holds at move 19,698,721 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LRLRRRLRLLRLRLLL.csv) · [Onset window and numbered turns](../../data/sixteen/evidence.zip) · [Verification](../../METHODS.md#the-224-sixteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LRLRRRLRLLRLRLLL/highway`, `LRLRRRLRLLRLRLLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLRRRLRLLRLRLLL` in the evidence tables.

`python3 tools/evidence.py LRLRRRLRLLRLRLLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLRRRLRLLRLRLLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLRRRLRLLRLRLLL 398 1 3 19457055
```
<!-- /claim-evidence -->
