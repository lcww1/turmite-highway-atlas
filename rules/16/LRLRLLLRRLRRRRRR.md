# LRLRLLLRRLRRRRRR

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLRLLLRRLRRRRRR) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/e2c33888df39c061cfcc.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LRLRLLLRRLRRRRRR](../../images/LRLRLLLRRLRRRRRR.png)

| Quantity | Value |
|---|---:|
| First repeating position | 507,085 |
| Position and incoming heading | 507,086 |
| Full read/write event | 507,090 |
| Least period | 2,208 |
| Displacement (east, north) | (+4, -12) |

**Previously reported.** Volunteer 64,906 is the literal spelling. All three dated maps assign it to highway 2744. The atlas archived the physical trace in v1.30.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=64906&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L64907) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.30.0/data/sixteen/certificates.csv#L2166)

**Drawing and traversal.** 512 edges per shortest spatial repeat. The v1.30.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-224-sixteen-letter-drawings)

The propagation check holds at move 567,456 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LRLRLLLRRLRRRRRR.csv) · [Onset window and numbered turns](../../data/sixteen/evidence.zip) · [Verification](../../METHODS.md#the-224-sixteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LRLRLLLRRLRRRRRR/highway`, `LRLRLLLRRLRRRRRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLRLLLRRLRRRRRR` in the evidence tables.

`python3 tools/evidence.py LRLRLLLRRLRRRRRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLRLLLRRLRRRRRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLRLLLRRLRRRRRR 2208 4 -12 507090
```
<!-- /claim-evidence -->
