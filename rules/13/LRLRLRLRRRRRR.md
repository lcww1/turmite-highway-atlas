# LRLRLRLRRRRRR

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLRLRLRRRRRR) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/b4298e28c1588adfd6b6.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LRLRLRLRRRRRR](../../images/LRLRLRLRRRRRR.png)

| Quantity | Value |
|---|---:|
| First repeating position | 47,234 |
| Position and incoming heading | 47,235 |
| Full read/write event | 47,237 |
| Least period | 3,260 |
| Displacement (east, north) | (+24, +0) |

**Previously reported.** Volunteer 8,106 is the literal spelling. All three dated maps assign it to highway 558. The atlas archived the physical trace in v1.21.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=8106&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L8107) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.21.0/data/thirteen/certificates.csv#L302)

**Drawing and traversal.** 1,008 edges per shortest spatial repeat. The v1.21.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-72-thirteen-letter-drawings)

The propagation check holds at move 55,420 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LRLRLRLRRRRRR.csv) · [Onset window and numbered turns](../../data/thirteen/evidence.zip) · [Verification](../../METHODS.md#the-72-thirteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LRLRLRLRRRRRR/highway`, `LRLRLRLRRRRRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLRLRLRRRRRR` in the evidence tables.

`python3 tools/evidence.py LRLRLRLRRRRRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLRLRLRRRRRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLRLRLRRRRRR 3260 24 0 47237
```
<!-- /claim-evidence -->
