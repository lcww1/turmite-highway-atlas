# LRLRLRRLLLRRRR

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLRLRRLLLRRRR) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/fb760d04742e703cf339.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LRLRLRRLLLRRRR](../../images/LRLRLRRLLLRRRR.png)

| Quantity | Value |
|---|---:|
| First repeating position | 25,910 |
| Position and incoming heading | 25,911 |
| Full read/write event | 25,920 |
| Least period | 218 |
| Displacement (east, north) | (-1, -3) |

**Previously reported.** Volunteer 15,466 is the literal spelling. All three dated maps assign it to highway 943. The atlas archived the physical trace in v1.24.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=15466&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L15467) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.24.0/data/fourteen/certificates.csv#L388)

**Drawing and traversal.** 68 edges per shortest spatial repeat. The v1.24.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-111-fourteen-letter-drawings)

The propagation check holds at move 28,122 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LRLRLRRLLLRRRR.csv) · [Onset window and numbered turns](../../data/fourteen/evidence.zip) · [Verification](../../METHODS.md#the-111-fourteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LRLRLRRLLLRRRR/highway`, `LRLRLRRLLLRRRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLRLRRLLLRRRR` in the evidence tables.

`python3 tools/evidence.py LRLRLRRLLLRRRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLRLRRLLLRRRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLRLRRLLLRRRR 218 -1 -3 25920
```
<!-- /claim-evidence -->
