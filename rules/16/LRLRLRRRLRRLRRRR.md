# LRLRLRRRLRRLRRRR

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLRLRRRLRRLRRRR) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/dca7e51729fe26943ba8.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LRLRLRRRLRRLRRRR](../../images/LRLRLRRRLRRLRRRR.png)

| Quantity | Value |
|---|---:|
| First repeating position | 1,181,958 |
| Position and incoming heading | 1,181,959 |
| Full read/write event | 1,182,055 |
| Least period | 830 |
| Displacement (east, north) | (+3, -11) |

**Previously reported.** Volunteer 63,210 is the literal spelling. All three dated maps assign it to highway 2684. The atlas archived the physical trace in v1.30.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=63210&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L63211) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.30.0/data/sixteen/certificates.csv#L2057)

**Drawing and traversal.** 240 edges per shortest spatial repeat. The v1.30.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-224-sixteen-letter-drawings)

The propagation check holds at move 1,295,020 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LRLRLRRRLRRLRRRR.csv) · [Onset window and numbered turns](../../data/sixteen/evidence.zip) · [Verification](../../METHODS.md#the-224-sixteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LRLRLRRRLRRLRRRR/highway`, `LRLRLRRRLRRLRRRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLRLRRRLRRLRRRR` in the evidence tables.

`python3 tools/evidence.py LRLRLRRRLRRLRRRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLRLRRRLRRLRRRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLRLRRRLRRLRRRR 830 3 -11 1182055
```
<!-- /claim-evidence -->
